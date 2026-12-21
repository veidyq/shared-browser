'use strict';

// VPN для сайтов: локальное ядро Xray поднимает SOCKS5 на 127.0.0.1 и
// пропускает через узел подписки только трафик вкладок браузера. Сигналинг,
// WebRTC-трансляция, обновления и остальной интернет идут напрямую.
//
// Ссылка подписки — секрет: хранится только в settings.json на этом ПК,
// в исходники и релизы не попадает.

const { app, session, net, ipcMain, BrowserWindow } = require('electron');
const fs = require('fs');
const path = require('path');
const http = require('http');
const https = require('https');
const netMod = require('net');
const { spawn } = require('child_process');

const CACHE_TTL_MS = 12 * 60 * 60 * 1000;
const FETCH_TIMEOUT_MS = 20000;
const START_TIMEOUT_MS = 9000;
const EXIT_IP_URL = 'https://ipv4.icanhazip.com';
const MAX_SUB_BYTES = 4 * 1024 * 1024;

function unpackedPath(p) {
  const s = String(p);
  return s.includes('app.asar') ? s.replace(/app\.asar(?=[\\/]|$)/, 'app.asar.unpacked') : s;
}

function createVpn({ partition, getSettings, saveSettings }) {
  const vpnDir = () => path.join(app.getPath('userData'), 'vpn');
  const cacheFile = () => path.join(vpnDir(), 'sub.json');
  const configFile = () => path.join(vpnDir(), 'config.json');
  const xrayDir = () => unpackedPath(path.join(__dirname, 'vendor', 'xray'));
  const xrayExe = () => path.join(xrayDir(), process.platform === 'win32' ? 'xray.exe' : 'xray');

  let child = null;
  let port = 0;
  let runningKey = '';
  let nodes = [];
  let cache = { url: '', fetchedAt: 0 };
  let queue = Promise.resolve();
  let exitCheckSeq = 0;

  const state = {
    enabled: false,
    phase: 'off', // off | loading | starting | on | error
    text: 'Выключен',
    error: '',
    subUrl: '',
    node: 0,
    nodes: [],
    exitIp: '',
  };

  function vpnCfg() {
    const st = getSettings() || {};
    const v = st.vpn && typeof st.vpn === 'object' ? st.vpn : {};
    return {
      enabled: Boolean(v.enabled),
      subUrl: String(v.subUrl || '').trim(),
      node: Number.isFinite(Number(v.node)) ? Math.max(0, Math.floor(Number(v.node))) : 0,
    };
  }

  function saveVpn(patch) {
    const next = Object.assign({ enabled: false, subUrl: '', node: 0 }, vpnCfg(), patch || {});
    next.enabled = Boolean(next.enabled);
    next.subUrl = String(next.subUrl || '').trim();
    next.node = Math.max(0, Math.floor(Number(next.node) || 0));
    saveSettings({ vpn: next });
    return next;
  }

  function publicState() {
    return {
      enabled: state.enabled,
      phase: state.phase,
      text: state.text,
      error: state.error,
      subUrl: state.subUrl,
      node: state.node,
      nodes: state.nodes.map(n => ({ name: n.name, net: n.net || '', proto: n.proto || '' })),
      exitIp: state.exitIp,
    };
  }

  function sendState() {
    const st = publicState();
    for (const w of BrowserWindow.getAllWindows()) {
      try {
        if (!w.isDestroyed()) w.webContents.send('vpn-state', st);
      } catch {}
    }
  }

  function setPhase(phase, text, error) {
    state.phase = phase;
    state.text = text || 'Выключен';
    state.error = error || '';
  }

  function shortErr(err) {
    const s = String((err && err.message) || err || 'ошибка');
    return s.length > 180 ? s.slice(0, 180) + '…' : s;
  }

  // -------------------------------------------------------------------------
  // Подписка и список узлов

  function httpGet(url, redirects = 0) {
    return new Promise((resolve, reject) => {
      let u;
      try { u = new URL(url); } catch { reject(new Error('неверная ссылка подписки')); return; }
      if (u.protocol !== 'http:' && u.protocol !== 'https:') { reject(new Error('ссылка должна быть http(s)')); return; }
      const mod = u.protocol === 'http:' ? http : https;
      let req;
      try {
        req = mod.get(u, {
          timeout: FETCH_TIMEOUT_MS,
          headers: { 'User-Agent': 'SharedBrowser/' + app.getVersion(), Accept: '*/*' },
        }, res => {
          const code = res.statusCode || 0;
          if (code >= 300 && code < 400 && res.headers.location && redirects < 4) {
            res.resume();
            let next;
            try { next = new URL(res.headers.location, u).toString(); } catch { reject(new Error('плохой редирект подписки')); return; }
            httpGet(next, redirects + 1).then(resolve, reject);
            return;
          }
          if (code < 200 || code >= 300) { res.resume(); reject(new Error('подписка ответила HTTP ' + code)); return; }
          const chunks = [];
          let size = 0;
          let done = false;
          res.on('data', c => {
            if (done) return;
            size += c.length;
            if (size > MAX_SUB_BYTES) { done = true; try { req.destroy(); } catch {} reject(new Error('подписка слишком большая')); return; }
            chunks.push(c);
          });
          res.on('end', () => { if (!done) { done = true; resolve(Buffer.concat(chunks).toString('utf8')); } });
          res.on('error', err => { if (!done) { done = true; reject(new Error(String((err && err.message) || err))); } });
        });
      } catch (err) {
        reject(new Error(String((err && err.message) || err)));
        return;
      }
      req.on('timeout', () => { try { req.destroy(new Error('таймаут загрузки подписки')); } catch {} });
      req.on('error', err => reject(new Error(String((err && err.message) || 'сетевая ошибка'))));
    });
  }

  function cleanNodeName(raw, ob, idx) {
    let s = String(raw || '')
      .replace(/[\u{1F000}-\u{1FAFF}\u{2600}-\u{27BF}\u{FE0F}\u{200D}\u{2190}-\u{21FF}]/gu, ' ')
      .replace(/\s+/g, ' ')
      .trim();
    if (!s) {
      const netw = ob && ob.streamSettings && ob.streamSettings.network;
      s = ((ob && ob.protocol) || 'proxy') + (netw ? ' ' + netw : '');
    }
    return s || ('Узел ' + (idx + 1));
  }

  function parseSubscription(text) {
    const trimmed = String(text || '').trim();
    let data = null;
    try { data = JSON.parse(trimmed); } catch {
      try { data = JSON.parse(Buffer.from(trimmed, 'base64').toString('utf8')); } catch { data = null; }
    }
    let arr = Array.isArray(data) ? data : null;
    if (!arr && data && typeof data === 'object') {
      for (const k of ['nodes', 'configs', 'outbounds', 'data']) {
        if (Array.isArray(data[k])) { arr = data[k]; break; }
      }
    }
    if (!arr) throw new Error('подписка не в формате Xray JSON');
    const out = [];
    for (const cfg of arr) {
      if (!cfg || typeof cfg !== 'object' || !Array.isArray(cfg.outbounds)) continue;
      const ob = cfg.outbounds.find(o => o && typeof o.protocol === 'string'
        && !['freedom', 'blackhole', 'dns', 'loopback'].includes(o.protocol));
      if (!ob) continue;
      out.push({
        name: cleanNodeName(cfg.remarks, ob, out.length),
        proto: ob.protocol || '',
        net: (ob.streamSettings && ob.streamSettings.network) || '',
        config: cfg,
      });
    }
    return out;
  }

  function loadCache() {
    try {
      const raw = JSON.parse(fs.readFileSync(cacheFile(), 'utf8'));
      if (raw && Array.isArray(raw.nodes)) {
        cache = { url: String(raw.url || ''), fetchedAt: Number(raw.fetchedAt) || 0 };
        return raw.nodes.filter(n => n && n.config && Array.isArray(n.config.outbounds));
      }
    } catch {}
    return [];
  }

  function saveCache(url, list) {
    try {
      fs.mkdirSync(vpnDir(), { recursive: true });
      fs.writeFileSync(cacheFile(), JSON.stringify({ url, fetchedAt: Date.now(), nodes: list }), 'utf8');
    } catch (err) {
      console.error('vpn cache:', err && err.message ? err.message : err);
    }
  }

  async function ensureNodes(url, force) {
    const fromDisk = loadCache();
    const fresh = cache.url === url && fromDisk.length > 0 && Date.now() - cache.fetchedAt < CACHE_TTL_MS;
    if (!force && fresh) {
      nodes = fromDisk;
      return { fromCache: true };
    }
    try {
      const text = await httpGet(url);
      const list = parseSubscription(text);
      if (!list.length) throw new Error('в подписке нет узлов');
      nodes = list;
      saveCache(url, list);
      return { fromCache: false };
    } catch (err) {
      if (cache.url === url && fromDisk.length > 0) {
        nodes = fromDisk;
        return { fromCache: true, stale: true, error: shortErr(err) };
      }
      throw err;
    }
  }

  // -------------------------------------------------------------------------
  // Ядро Xray

  function freePort() {
    return new Promise((resolve, reject) => {
      const srv = netMod.createServer();
      srv.unref();
      srv.once('error', reject);
      srv.listen(0, '127.0.0.1', () => {
        const p = srv.address().port;
        srv.close(() => resolve(p));
      });
    });
  }

  function waitPort(p, timeoutMs) {
    const started = Date.now();
    return new Promise((resolve, reject) => {
      const attempt = () => {
        const s = netMod.connect({ host: '127.0.0.1', port: p });
        let settled = false;
        const retry = () => {
          if (settled) return;
          settled = true;
          try { s.destroy(); } catch {}
          if (Date.now() - started > timeoutMs) reject(new Error('таймаут запуска ядра'));
          else setTimeout(attempt, 120);
        };
        s.once('connect', () => {
          if (settled) return;
          settled = true;
          try { s.destroy(); } catch {}
          resolve();
        });
        s.once('error', retry);
        s.once('timeout', retry);
        s.setTimeout(400);
      };
      attempt();
    });
  }

  function buildConfig(cfg, p) {
    const c = JSON.parse(JSON.stringify(cfg));
    delete c.remarks;
    c.log = { loglevel: 'warning' };
    const sniff = (Array.isArray(c.inbounds) && c.inbounds[0] && c.inbounds[0].sniffing)
      || { enabled: true, routeOnly: false, destOverride: ['http', 'tls', 'quic'] };
    c.inbounds = [{
      tag: 'socks',
      listen: '127.0.0.1',
      port: p,
      protocol: 'socks',
      settings: { udp: true, auth: 'noauth' },
      sniffing: sniff,
    }];
    return c;
  }

  function killCore() {
    runningKey = '';
    if (child) {
      const p = child;
      child = null;
      try { p.kill(); } catch {}
    }
    port = 0;
  }

  function startCore(node) {
    return freePort().then(p => new Promise((resolve, reject) => {
      let cfg;
      try {
        cfg = buildConfig(node.config, p);
        fs.mkdirSync(vpnDir(), { recursive: true });
        fs.writeFileSync(configFile(), JSON.stringify(cfg, null, 1), 'utf8');
      } catch (err) {
        reject(new Error('не записать конфиг: ' + shortErr(err)));
        return;
      }
      const dir = xrayDir();
      let stderr = '';
      let proc;
      try {
        proc = spawn(xrayExe(), ['run', '-c', configFile()], {
          cwd: dir,
          windowsHide: true,
          env: Object.assign({}, process.env, { XRAY_LOCATION_ASSET: dir }),
          stdio: ['ignore', 'ignore', 'pipe'],
        });
      } catch (err) {
        reject(new Error('ядро не запустилось: ' + shortErr(err)));
        return;
      }
      proc.stderr.on('data', d => { stderr = (stderr + String(d)).slice(-4000); });
      proc.on('error', err => { stderr += '\n' + String((err && err.message) || err); });
      proc.on('exit', () => {
        if (child !== proc) return;
        child = null;
        port = 0;
        runningKey = '';
        if (state.enabled && state.phase === 'on') {
          state.exitIp = '';
          setPhase('error', 'Ядро VPN остановилось');
          sendState();
        }
      });
      waitPort(p, START_TIMEOUT_MS).then(() => {
        child = proc;
        port = p;
        resolve();
      }, err => {
        try { proc.kill(); } catch {}
        const last = stderr.split(/\r?\n/).filter(Boolean).pop() || shortErr(err);
        reject(new Error('ядро не запустилось: ' + last.slice(0, 160)));
      });
    }));
  }

  async function clearProxy() {
    const ses = session.fromPartition(partition);
    try { await ses.setProxy({ mode: 'direct' }); } catch {}
    try { await ses.closeAllConnections(); } catch {}
  }

  async function stopCore() {
    killCore();
    state.exitIp = '';
    await clearProxy();
  }

  async function applyProxy(p) {
    const ses = session.fromPartition(partition);
    await ses.setProxy({
      proxyRules: 'socks5://127.0.0.1:' + p,
      proxyBypassRules: 'localhost;127.0.0.1;[::1]',
    });
    try { await ses.closeAllConnections(); } catch {}
  }

  function checkExitIp() {
    return new Promise(resolve => {
      let done = false;
      const finish = v => { if (!done) { done = true; resolve(v || ''); } };
      try {
        const req = net.request({ method: 'GET', url: EXIT_IP_URL, session: session.fromPartition(partition), useSessionCookies: false });
        const timer = setTimeout(() => { try { req.abort(); } catch {} finish(''); }, 9000);
        let body = '';
        req.on('response', res => {
          res.on('data', c => { if (body.length < 300) body += c.toString(); });
          res.on('end', () => { clearTimeout(timer); const m = /\b\d{1,3}(?:\.\d{1,3}){3}\b/.exec(body); finish(m ? m[0] : ''); });
          res.on('error', () => { clearTimeout(timer); finish(''); });
        });
        req.on('error', () => { clearTimeout(timer); finish(''); });
        req.on('abort', () => { clearTimeout(timer); finish(''); });
        req.end();
      } catch { finish(''); }
    });
  }

  function onText(node) {
    return 'Включён: ' + node.name + (state.exitIp ? ' · выход ' + state.exitIp : '');
  }

  async function refreshExitIp(key, node) {
    const seq = ++exitCheckSeq;
    const ip = await checkExitIp();
    if (seq !== exitCheckSeq) return;
    if (!state.enabled || state.phase !== 'on' || runningKey !== key) return;
    state.exitIp = ip;
    setPhase('on', onText(node));
    sendState();
  }

  // -------------------------------------------------------------------------
  // Состояние: включить/выключить/сменить узел

  async function doSync(force) {
    const cfg = vpnCfg();
    state.enabled = cfg.enabled;
    state.subUrl = cfg.subUrl;
    state.node = cfg.node;
    state.nodes = nodes;

    if (!state.enabled) {
      await stopCore();
      setPhase('off', 'Выключен · вкладки идут напрямую');
      // Даже выключенным показываем список узлов в настройках: если кэша нет
      // или ссылка сменилась — тихо подтягиваем подписку (ядро не запускаем).
      if (state.subUrl && fs.existsSync(xrayExe()) && (cache.url !== state.subUrl || !nodes.length)) {
        try {
          await ensureNodes(state.subUrl, false);
          state.node = Math.max(0, Math.min(Math.max(0, nodes.length - 1), state.node));
        } catch {}
      }
      state.nodes = nodes;
      sendState();
      return;
    }
    if (!state.subUrl) {
      await stopCore();
      setPhase('error', 'Включи VPN не получится: укажи ссылку подписки', 'no-sub-url');
      sendState();
      return;
    }
    if (!fs.existsSync(xrayExe())) {
      await stopCore();
      setPhase('error', 'Ядро Xray не найдено: ' + xrayExe(), 'no-core');
      sendState();
      return;
    }

    setPhase('loading', 'Загружаю подписку…');
    sendState();
    try {
      await ensureNodes(state.subUrl, force);
    } catch (err) {
      state.nodes = nodes;
      await stopCore();
      setPhase('error', 'Подписка: ' + shortErr(err), shortErr(err));
      sendState();
      return;
    }
    if (!nodes.length) {
      state.nodes = [];
      await stopCore();
      setPhase('error', 'В подписке нет узлов', 'no-nodes');
      sendState();
      return;
    }
    const idx = Math.max(0, Math.min(nodes.length - 1, state.node));
    state.node = idx;
    state.nodes = nodes;
    const node = nodes[idx];
    const key = state.subUrl + '|' + idx;

    if (runningKey === key && child && port) {
      await applyProxy(port);
      setPhase('on', onText(node));
      sendState();
      refreshExitIp(key, node);
      return;
    }

    setPhase('starting', 'Запускаю VPN…');
    sendState();
    try {
      killCore();
      await startCore(node);
      await applyProxy(port);
      runningKey = key;
    } catch (err) {
      await stopCore();
      setPhase('error', 'VPN: ' + shortErr(err), shortErr(err));
      sendState();
      return;
    }
    setPhase('on', onText(node));
    sendState();
    refreshExitIp(key, node);
  }

  function enqueue(force) {
    queue = queue.then(() => doSync(force)).catch(err => {
      console.error('vpn:', err && err.message ? err.message : err);
      setPhase('error', 'VPN: ' + shortErr(err), shortErr(err));
      sendState();
    });
    return queue;
  }

  function init() {
    // Что было в кэше прошлого запуска — сразу в состояние, чтобы UI видел список.
    nodes = loadCache();
    state.nodes = nodes;
    state.subUrl = vpnCfg().subUrl;

    ipcMain.handle('vpn-get', async () => {
      const st = publicState();
      try { st.proxyWeb = await session.fromPartition(partition).resolveProxy('https://example.com'); } catch {}
      try { st.proxyDefault = await session.defaultSession.resolveProxy('https://example.com'); } catch {}
      return st;
    });
    ipcMain.handle('vpn-set', async (e, patch) => {
      const p = patch && typeof patch === 'object' ? patch : {};
      const clean = {};
      if (p.enabled !== undefined) clean.enabled = Boolean(p.enabled);
      if (p.subUrl !== undefined) clean.subUrl = String(p.subUrl || '').trim();
      if (p.node !== undefined) clean.node = Number(p.node) || 0;
      if (Object.keys(clean).length) saveVpn(clean);
      await enqueue(false);
      return publicState();
    });
    ipcMain.handle('vpn-refresh', async () => {
      await enqueue(true);
      return publicState();
    });

    const killOnExit = () => { try { killCore(); } catch {} };
    app.on('before-quit', killOnExit);
    app.on('will-quit', killOnExit);

    enqueue(false);
  }

  return {
    init,
    sync: () => enqueue(false),
    refresh: () => enqueue(true),
    dispose: () => { exitCheckSeq++; killCore(); },
    getState: publicState,
  };
}

module.exports = { createVpn };
