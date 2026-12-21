'use strict';

const {
  app, BrowserWindow, Menu, ipcMain, session, webContents, clipboard,
  desktopCapturer, powerSaveBlocker, screen, dialog,
} = require('electron');
const path = require('path');
const crypto = require('crypto');
const fs = require('fs');
const os = require('os');
const dgram = require('dgram');
const https = require('https');
const http = require('http');
const { spawn } = require('child_process');
const { WebSocketServer } = require('ws');
const { createVpn } = require('./vpn');

// Сессия вкладок браузера: отдельный профиль от host.html, чтобы прокси VPN
// действовал только на сайты, а сигналинг, WebRTC и остальное приложение шли напрямую.
const WEB_PARTITION = 'persist:web';
function webSession() { return session.fromPartition(WEB_PARTITION); }

const TOKEN = crypto.randomBytes(4).toString('hex'); // 8 hex-символов — код комнаты
const AUTOSTART = process.argv.includes('--autostart');
const FORCE_HZ = (() => {
  const a = process.argv.find(x => x.startsWith('--force-hz='));
  const n = a ? Number(a.split('=')[1]) : 0;
  return Number.isFinite(n) && n >= 24 && n <= 360 ? Math.round(n) : 0;
})();
// Отладочные флаги для проверки сценариев без смены железа/настроек Windows
const FORCE_SCREEN = (() => {
  const a = process.argv.find(x => x.startsWith('--force-screen='));
  const m = a && /^(\d{3,5})x(\d{3,5})$/.exec(a.split('=')[1]);
  if (!m) return null;
  const w = Number(m[1]), h = Number(m[2]);
  return w >= 640 && h >= 360 && w <= 7680 && h <= 4320 ? { w, h } : null;
})();

// Плееры на сайтах должны запускаться сами, в том числе со звуком.
app.commandLine.appendSwitch('autoplay-policy', 'no-user-gesture-required');
// Меньше буфер звукового устройства: ниже задержка звука у гостя и захвата.
app.commandLine.appendSwitch('audio-buffer-size', '128');

// Раздельные кэши для ролей: иначе два экземпляра на одном ПК (хост и гость)
// дерутся за один каталог Chromium и сыплют ошибками дискового кэша.
const ROLE = process.argv.includes('--guest') ? 'guest' : process.argv.includes('--host') ? 'host' : 'main';
const dbgArg = process.argv.find(a => a.startsWith('--debug-port='));
const DBG_PORT = dbgArg ? dbgArg.split('=')[1] : '';
if (ROLE !== 'main' || DBG_PORT) {
  app.setPath('userData', path.join(app.getPath('userData'), ROLE + (DBG_PORT ? '-' + DBG_PORT : '')));
}
if (dbgArg) {
  app.commandLine.appendSwitch('remote-debugging-port', DBG_PORT);
  app.commandLine.appendSwitch('remote-allow-origins', '*');
  app.commandLine.appendSwitch('disable-backgrounding-occluded-windows');
  app.commandLine.appendSwitch('disable-renderer-backgrounding');
  app.commandLine.appendSwitch('disable-features', 'CalculateNativeWinOcclusion');
}

let indexWin = null;
let hostWin = null;
let shareActive = false; // идёт показ: автообновление не прерывает его
const autoUpdate = { busy: false, pending: null, installing: false };
let guestWin = null;
let viewContents = null;
let viewSize = { w: 1920, h: 1080 };
let allowControl = true;
let captureMode = 'webview'; // 'webview' | 'window'
let selectedSourceId = null;
let cachedSources = [];
let sleepBlocker = null;
const SIGNAL_PORT = 47610;
const DISCOVER_PORT = 47611;
// Публичный репозиторий с релизами: из него приложение проверяет и ставит обновления.
const UPDATE_REPO = 'veidyq/shared-browser';
let signalHub = null;
let signalDisc = null;
let vpn = null;

// ---------------------------------------------------------------------------
// Настройки (кодек, битрейт, расширения), общие для окон роли

function settingsFile() {
  return path.join(app.getPath('userData'), 'settings.json');
}
function loadSettings() {
  try { return JSON.parse(fs.readFileSync(settingsFile(), 'utf8')) || {}; } catch { return {}; }
}
function saveSettings(patch) {
  const next = Object.assign({ overlay: true, codec: 'auto', maxBitrate: 0, warnChannel: true, extensions: [] }, loadSettings(), patch || {});
  try { fs.mkdirSync(path.dirname(settingsFile()), { recursive: true }); fs.writeFileSync(settingsFile(), JSON.stringify(next, null, 2)); } catch (err) { console.error('settings:', err.message); }
  return next;
}

// ---------------------------------------------------------------------------
// Локальный сигналинг на ПК хоста: WebSocket-хаб + UDP-обнаружение в LAN.
// Публичные MQTT-брокеры остаются резервом для интернета.

function startSignalHub() {
  if (signalHub) return;
  try {
    signalHub = new WebSocketServer({ host: '0.0.0.0', port: SIGNAL_PORT });
    const rooms = new Map();
    signalHub.on('connection', ws => {
      let room = '';
      ws.on('message', raw => {
        let m;
        try { m = JSON.parse(String(raw)); } catch { return; }
        if (m && m.type === 'join') {
          room = String(m.room || '');
          ws.role = m.role === 'host' ? 'host' : 'guest';
          ws.sid = String(m.sid || '');
          if (!rooms.has(room)) rooms.set(room, new Set());
          rooms.get(room).add(ws);
          return;
        }
        if (!room || !m || typeof m !== 'object') return;
        const set = rooms.get(room);
        if (!set) return;
        for (const peer of set) {
          if (peer === ws || peer.readyState !== 1) continue;
          if (ws.role === 'host') {
            if (peer.role === 'host') continue;
            if (m.to && peer.sid && peer.sid !== m.to) continue;
          } else if (peer.role !== 'host') {
            continue;
          }
          try { peer.send(JSON.stringify(m)); } catch {}
        }
      });
      ws.on('close', () => {
        const set = rooms.get(room);
        if (set) { set.delete(ws); if (!set.size) rooms.delete(room); }
      });
      ws.on('error', () => {});
    });
    signalHub.on('error', err => console.error('signal hub:', err && err.message));
  } catch (err) {
    console.error('signal hub start:', err.message);
  }
  try {
    signalDisc = dgram.createSocket({ type: 'udp4', reuseAddr: true });
    signalDisc.on('message', (buf, rinfo) => {
      const text = buf.toString('utf8');
      if (!text.startsWith('SB_DISCOVER ')) return;
      const reply = Buffer.from(JSON.stringify({ type: 'SB_HERE', port: SIGNAL_PORT }));
      try { signalDisc.send(reply, rinfo.port, rinfo.address); } catch {}
    });
    signalDisc.on('error', () => {});
    signalDisc.bind(DISCOVER_PORT, '0.0.0.0');
  } catch (err) {
    console.error('discover responder:', err.message);
  }
}

function discoverHost(code, timeoutMs = 1800) {
  return new Promise(resolve => {
    let done = false;
    const socket = dgram.createSocket('udp4');
    const finish = url => {
      if (done) return;
      done = true;
      try { socket.close(); } catch {}
      resolve(url);
    };
    socket.on('message', (buf, rinfo) => {
      try {
        const m = JSON.parse(buf.toString('utf8'));
        if (m && m.type === 'SB_HERE') finish('ws://' + rinfo.address + ':' + (Number(m.port) || SIGNAL_PORT));
      } catch {}
    });
    socket.on('error', () => finish(null));
    socket.bind(0, () => {
      const payload = Buffer.from('SB_DISCOVER ' + code);
      const send = () => {
        try { socket.setBroadcast(true); } catch {}
        try { socket.send(payload, DISCOVER_PORT, '127.0.0.1'); } catch {}
        try { socket.send(payload, DISCOVER_PORT, '255.255.255.255'); } catch {}
      };
      send();
      setTimeout(send, 350);
      setTimeout(send, 800);
      setTimeout(() => finish(null), timeoutMs);
    });
  });
}

// ---------------------------------------------------------------------------
// Расширения Chrome (распакованные папки)

const loadedExt = new Map();
async function loadExtDir(dir) {
  const abs = path.resolve(dir);
  try {
    const ses = webSession();
    const exts = ses.extensions;
    const ext = exts && typeof exts.loadExtension === 'function'
      ? await exts.loadExtension(abs, { allowFileAccess: true })
      : await ses.loadExtension(abs, { allowFileAccess: true });
    loadedExt.set(abs, { path: abs, id: ext.id, name: ext.name || path.basename(abs), version: ext.version || '', ok: true });
  } catch (err) {
    loadedExt.set(abs, { path: abs, id: '', name: path.basename(abs), version: '', ok: false, error: err.message });
  }
}
function unpackedPath(p) {
  return String(p).includes('app.asar') ? String(p).replace(/app\.asar(?=[\/]|$)/, 'app.asar.unpacked') : String(p);
}
async function loadBundledExtensions() {
  // AdGuard AdBlocker поставляется с приложением и загружается всегда.
  try {
    const dir = unpackedPath(path.join(__dirname, 'vendor', 'adguard'));
    const abs = path.resolve(dir);
    if (fs.existsSync(path.join(abs, 'manifest.json')) && !loadedExt.has(abs)) {
      await loadExtDir(abs);
    }
  } catch (err) {
    console.error('bundled extension:', err && err.message ? err.message : err);
  }
}
async function loadSavedExtensions() {
  const st = loadSettings();
  for (const dir of Array.isArray(st.extensions) ? st.extensions : []) {
    if (dir && fs.existsSync(dir)) await loadExtDir(dir);
  }
  await loadBundledExtensions();
}
function extensionList() {
  return [...loadedExt.values()];
}

function detectVpn() {
  const names = [];
  try {
    const ifs = os.networkInterfaces();
    for (const [name, list] of Object.entries(ifs)) {
      if ((list || []).some(a => a.family === 'IPv4' && !a.internal)) names.push(name);
    }
  } catch {}
  const re = /(vpn|happ|wireguard|wintun|openvpn|tailscale|nord|proton|outline|clash|sing-?box|v2ray|xray|zerotier|cloudflare|warp|radmin|tap-)/i;
  const hits = names.filter(n => re.test(n));
  return { suspected: hits.length > 0, hits, interfaces: names };
}

// ---------------------------------------------------------------------------
// Обновления через настройки: GitHub Releases (последний релиз + Setup exe)

function compareVersions(a, b) {
  const pa = String(a || '0').replace(/^v/i, '').split(/[.\-+]/).map(x => parseInt(x, 10) || 0);
  const pb = String(b || '0').replace(/^v/i, '').split(/[.\-+]/).map(x => parseInt(x, 10) || 0);
  for (let i = 0; i < Math.max(pa.length, pb.length); i++) {
    const x = pa[i] || 0, y = pb[i] || 0;
    if (x !== y) return x > y ? 1 : -1;
  }
  return 0;
}

function httpGet(url, redirects = 4) {
  return new Promise((resolve, reject) => {
    const mod = /^http:\/\//i.test(url) ? http : https;
    const req = mod.get(url, {
      headers: {
        'User-Agent': 'SharedBrowser/' + app.getVersion(),
        Accept: 'application/vnd.github+json',
      },
    }, res => {
      if (res.statusCode >= 300 && res.statusCode < 400 && res.headers.location && redirects > 0) {
        res.resume();
        resolve(httpGet(res.headers.location, redirects - 1));
        return;
      }
      resolve(res);
    });
    req.on('error', reject);
    req.setTimeout(15000, () => req.destroy(new Error('timeout')));
  });
}

async function checkUpdate() {
  const current = app.getVersion();
  try {
    const res = await httpGet(`https://api.github.com/repos/${UPDATE_REPO}/releases/latest`);
    if (res.statusCode === 404) {
      res.resume();
      return { ok: true, current, latest: current, hasUpdate: false };
    }
    if (res.statusCode !== 200) {
      res.resume();
      return { ok: false, current, error: 'GitHub ответил ' + res.statusCode };
    }
    let text = '';
    res.setEncoding('utf8');
    for await (const chunk of res) text += chunk;
    const data = JSON.parse(text);
    const latest = String(data.tag_name || '').replace(/^v/i, '');
    const assets = Array.isArray(data.assets) ? data.assets : [];
    const asset = assets.find(a => /Setup-.*\.exe$/i.test(a.name))
      || assets.find(a => /Setup.*\.exe$/i.test(a.name))
      || assets.find(a => /portable.*\.exe$/i.test(a.name))
      || assets.find(a => /\.exe$/i.test(a.name));
    const hasUpdate = Boolean(latest) && compareVersions(latest, current) > 0 && Boolean(asset);
    return {
      ok: true,
      current,
      latest: latest || current,
      hasUpdate,
      url: data.html_url || '',
      asset: asset ? { name: asset.name, size: asset.size, downloadUrl: asset.browser_download_url } : null,
    };
  } catch (err) {
    return { ok: false, current, error: (err && err.message) || 'нет связи' };
  }
}

async function downloadUpdate(payload) {
  const asset = payload || {};
  const url = String(asset.downloadUrl || '');
  if (!/^https:\/\//i.test(url)) return { ok: false, error: 'неверная ссылка' };
  const dir = path.join(app.getPath('userData'), 'updates');
  fs.mkdirSync(dir, { recursive: true });
  const name = path.basename(String(asset.name || 'SharedBrowser-Setup.exe')).replace(/[^\w.\-]+/g, '_');
  if (!/\.exe$/i.test(name)) return { ok: false, error: 'неверное имя файла' };
  const dest = path.join(dir, name);
  const tmp = dest + '.part';
  const sendProgress = p => {
    if (hostWin && !hostWin.isDestroyed()) hostWin.webContents.send('update-progress', p);
  };
  try {
    const res = await httpGet(url);
    if (res.statusCode !== 200) {
      res.resume();
      return { ok: false, error: 'HTTP ' + res.statusCode };
    }
    const total = Number(res.headers['content-length']) || Number(asset.size) || 0;
    await new Promise((resolve, reject) => {
      const out = fs.createWriteStream(tmp);
      let received = 0;
      let last = 0;
      res.on('data', chunk => {
        received += chunk.length;
        const now = Date.now();
        if (now - last > 200) {
          last = now;
          sendProgress({ received, total });
        }
      });
      res.on('error', reject);
      out.on('error', reject);
      out.on('finish', resolve);
      res.pipe(out);
    });
    try { fs.renameSync(tmp, dest); } catch { fs.copyFileSync(tmp, dest); try { fs.rmSync(tmp, { force: true }); } catch {} }
    sendProgress({ received: total || fs.statSync(dest).size, total: total || fs.statSync(dest).size });
    return { ok: true, path: dest };
  } catch (err) {
    try { fs.rmSync(tmp, { force: true }); } catch {}
    return { ok: false, error: (err && err.message) || 'ошибка загрузки' };
  }
}

ipcMain.handle('update-check', () => checkUpdate());
ipcMain.handle('update-download', (e, payload) => downloadUpdate(payload));
ipcMain.handle('update-install', (e, filePath) => {
  const dir = path.join(app.getPath('userData'), 'updates');
  const abs = path.resolve(String(filePath || ''));
  if (!abs.startsWith(path.resolve(dir) + path.sep) || !/\.exe$/i.test(abs)) {
    return { ok: false, error: 'файл не найден' };
  }
  if (!fs.existsSync(abs)) return { ok: false, error: 'файл не найден' };
  // QA-хук: проверить скачивание обновления без запуска установщика.
  if (process.env.SB_QA_NO_INSTALL === '1') return { ok: false, error: 'QA: установка отключена' };
  try {
    const child = spawn(abs, ['/S', '--updated'], { detached: true, stdio: 'ignore' });
    child.unref();
    setTimeout(() => { try { app.quit(); } catch {} }, 500);
    return { ok: true };
  } catch (err) {
    return { ok: false, error: (err && err.message) || 'не удалось запустить' };
  }
});

// Автообновление: при старте и раз в 6 часов проверяем GitHub Releases,
// тихо скачиваем установщик и ставим его, как только не идёт показ.
function broadcast(channel, payload) {
  for (const w of BrowserWindow.getAllWindows()) {
    if (!w.isDestroyed()) w.webContents.send(channel, payload);
  }
}

function safeAssetName(name) {
  const base = path.basename(String(name || 'SharedBrowser-Setup.exe')).replace(/[^\w.\-]+/g, '_');
  return /\.exe$/i.test(base) ? base : 'SharedBrowser-Setup.exe';
}

function tryInstallPendingUpdate() {
  const p = autoUpdate.pending;
  if (!p || autoUpdate.installing || shareActive) return;
  autoUpdate.installing = true;
  broadcast('auto-update', { stage: 'installing', version: p.version });
  if (process.env.SB_QA_NO_INSTALL === '1') { autoUpdate.installing = false; return; }
  try {
    const child = spawn(p.file, ['/S', '--updated'], { detached: true, stdio: 'ignore' });
    child.unref();
    setTimeout(() => { try { app.quit(); } catch {} }, 800);
  } catch (err) {
    autoUpdate.installing = false;
  }
}

async function autoUpdateTick() {
  if (autoUpdate.busy || autoUpdate.pending || autoUpdate.installing) return;
  autoUpdate.busy = true;
  try {
    const res = await checkUpdate();
    if (!res || !res.ok || !res.hasUpdate || !res.asset) return;
    broadcast('auto-update', { stage: 'found', version: res.latest });
    const dir = path.join(app.getPath('userData'), 'updates');
    const dest = path.join(dir, safeAssetName(res.asset.name));
    let file = '';
    if (fs.existsSync(dest) && (!res.asset.size || fs.statSync(dest).size === Number(res.asset.size))) {
      file = dest;
    } else {
      const dl = await downloadUpdate(res.asset);
      if (!dl.ok) return;
      file = dl.path;
    }
    autoUpdate.pending = { version: res.latest, file };
    broadcast('auto-update', { stage: 'ready', version: res.latest });
    tryInstallPendingUpdate();
  } catch (err) {
    // автообновление не должно мешать работе приложения
  } finally {
    autoUpdate.busy = false;
  }
}


// ---------------------------------------------------------------------------
// Окна

function createIndexWindow() {
  indexWin = new BrowserWindow({
    width: 640,
    height: 460,
    resizable: false,
    title: 'Shared Browser',
    icon: path.join(__dirname, 'icon.ico'),
    backgroundColor: '#0f1115',
    webPreferences: { nodeIntegration: true, contextIsolation: false },
  });
  indexWin.loadFile(path.join(__dirname, 'index.html'));
  indexWin.on('closed', () => { indexWin = null; });
}

function createHostWindow() {
  if (hostWin && !hostWin.isDestroyed()) {
    hostWin.show();
    hostWin.focus();
    return;
  }
  const windowed = process.argv.includes('--windowed');
  const wa = screen.getPrimaryDisplay().workArea;
  hostWin = new BrowserWindow({
    x: windowed ? undefined : wa.x,
    y: windowed ? undefined : wa.y,
    width: windowed ? 1400 : wa.width,
    height: windowed ? 900 : wa.height,
    title: 'Shared Browser — показываю',
    icon: path.join(__dirname, 'icon.ico'),
    backgroundColor: '#0f1115',
    webPreferences: {
      nodeIntegration: true,
      contextIsolation: false,
      webviewTag: true,
      backgroundThrottling: false,
    },
  });
  const sendFs = () => {
    if (hostWin && !hostWin.isDestroyed()) {
      hostWin.webContents.send('fs-changed', { full: hostWin.isFullScreen(), screen: displaySizeFor(hostWin) });
    }
  };
  hostWin.on('enter-full-screen', sendFs);
  hostWin.on('leave-full-screen', sendFs);
  hostWin.on('moved', sendFs);
  hostWin.loadFile(path.join(__dirname, 'host.html'));
  hostWin.on('closed', () => { hostWin = null; });
}

function displaySizeFor(win) {
  try {
    const d = win && !win.isDestroyed() ? screen.getDisplayMatching(win.getBounds()) : screen.getPrimaryDisplay();
    return { w: Math.round(d.bounds.width), h: Math.round(d.bounds.height) };
  } catch {
    return { w: 1920, h: 1080 };
  }
}

function displayHz(win) {
  if (FORCE_HZ) return FORCE_HZ;
  try {
    const d = win && !win.isDestroyed() ? screen.getDisplayMatching(win.getBounds()) : screen.getPrimaryDisplay();
    const f = Math.round(Number(d.displayFrequency) || 0);
    return f >= 24 && f <= 360 ? f : 60;
  } catch {
    return 60;
  }
}

function createGuestWindow(code, name, signalUrl) {
  if (guestWin && !guestWin.isDestroyed()) guestWin.close();
  guestWin = new BrowserWindow({
    width: 1280,
    height: 800,
    title: 'Смотрим вместе',
    icon: path.join(__dirname, 'icon.ico'),
    backgroundColor: '#000000',
    webPreferences: {
      autoplayPolicy: 'no-user-gesture-required',
      backgroundThrottling: false,
      preload: path.join(__dirname, 'preload.js'),
    },
  });
  // --ontop: только для замеров на одном ПК, чтобы окно гостя не пряталось за полноэкранным хостом
  if (process.argv.includes('--ontop')) {
    try { guestWin.setAlwaysOnTop(true, 'screen-saver'); } catch {}
  }
  const query = { code, name: String(name || 'Гость'), hz: String(displayHz(guestWin)) };
  if (signalUrl) query.signal = signalUrl;
  guestWin.loadFile(path.join(__dirname, 'guest.html'), { query });
  guestWin.on('closed', () => { guestWin = null; });
}

// ---------------------------------------------------------------------------
// Ввод от гостя -> webview хоста

const SPECIAL_KEYS = {
  Enter: 'Enter',
  NumpadEnter: 'Enter',
  Backspace: 'Backspace',
  Delete: 'Delete',
  Tab: 'Tab',
  Escape: 'Escape',
  ArrowUp: 'Up',
  ArrowDown: 'Down',
  ArrowLeft: 'Left',
  ArrowRight: 'Right',
  Home: 'Home',
  End: 'End',
  PageUp: 'PageUp',
  PageDown: 'PageDown',
  Insert: 'Insert',
  CapsLock: 'Capslock',
  PrintScreen: 'PrintScreen',
};

function mapKey(msg) {
  const code = typeof msg.code === 'string' ? msg.code : '';
  const key = typeof msg.key === 'string' ? msg.key : '';
  if (key.length === 1) {
    if (key === ' ') return { accel: 'Space', char: ' ' };
    if (/^[\x21-\x7e]$/.test(key)) {
      const accel = /[a-z]/.test(key) ? key.toUpperCase() : key;
      return { accel, char: key };
    }
    return { textOnly: true, char: key };
  }
  if (SPECIAL_KEYS[code]) return { accel: SPECIAL_KEYS[code] };
  if (SPECIAL_KEYS[key]) return { accel: SPECIAL_KEYS[key] };
  if (/^F\d{1,2}$/.test(key)) return { accel: key };
  return null;
}

function applyGuestInput(msg) {
  const wc = viewContents;
  if (!allowControl) return;
  if (captureMode !== 'webview') return;
  if (!wc || wc.isDestroyed() || !msg || typeof msg !== 'object') return;

  const nx = Number(msg.x);
  const ny = Number(msg.y);
  const x = Number.isFinite(nx) ? nx : 0;
  const y = Number.isFinite(ny) ? ny : 0;
  const px = Math.max(0, Math.min(viewSize.w - 1, Math.round(x * viewSize.w)));
  const py = Math.max(0, Math.min(viewSize.h - 1, Math.round(y * viewSize.h)));

  if (msg.t === 'm') {
    if (msg.type === 'mousedown' || msg.type === 'mouseup') {
      const button = msg.button === 2 ? 'right' : msg.button === 1 ? 'middle' : 'left';
      const clickCount = Math.max(1, Math.min(3, Number(msg.clickCount) || 1));
      wc.sendInputEvent({ type: msg.type, x: px, y: py, button, clickCount });
    } else if (msg.type === 'mousemove') {
      wc.sendInputEvent({ type: 'mouseMove', x: px, y: py });
    } else if (msg.type === 'wheel') {
      const dx = Number(msg.dx) || 0;
      const dy = Number(msg.dy) || 0;
      wc.sendInputEvent({
        type: 'mouseWheel',
        x: px,
        y: py,
        deltaX: dx,
        deltaY: dy,
        wheelTicksX: dx / 120,
        wheelTicksY: dy / 120,
        canScroll: true,
      });
    }
    return;
  }

  if (msg.t === 'k') {
    const mods = [];
    if (msg.shift) mods.push('shift');
    if (msg.ctrl) mods.push('control');
    if (msg.alt) mods.push('alt');
    if (msg.meta) mods.push('meta');
    const m = mapKey(msg);
    if (!m) return;
    if (msg.type === 'keydown') {
      if (m.textOnly) {
        wc.insertText(m.char);
      } else {
        wc.sendInputEvent({ type: 'keyDown', keyCode: m.accel, modifiers: mods });
        if (m.char && !msg.ctrl && !msg.alt && !msg.meta) {
          wc.sendInputEvent({ type: 'char', keyCode: m.char, modifiers: mods });
        }
      }
    } else if (msg.type === 'keyup') {
      if (!m.textOnly) wc.sendInputEvent({ type: 'keyUp', keyCode: m.accel, modifiers: mods });
    }
  }
}

// ---------------------------------------------------------------------------
// IPC

function normalizeCode(raw) {
  const clean = String(raw || '').trim().toLowerCase().replace(/[^0-9a-f]/g, '');
  return /^[0-9a-f]{8}$/.test(clean) ? clean : null;
}

async function listSources() {
  cachedSources = await desktopCapturer.getSources({
    types: ['window', 'screen'],
    thumbnailSize: { width: 320, height: 180 },
    fetchWindowIcons: false,
  });
  const ownNames = ['Shared Browser', 'Смотрим вместе', 'shared-browser', 'Electron', '— показываю'];
  return cachedSources
    .filter(s => {
      if (s.name === 'Entire screen' || s.name === 'Screen 1' || s.name === 'Весь экран') return true;
      return !ownNames.some(n => s.name.indexOf(n) !== -1);
    })
    .map(s => ({ id: s.id, name: s.name, thumbnail: s.thumbnail.toDataURL() }));
}

ipcMain.handle('get-state', e => {
  const w = BrowserWindow.fromWebContents(e.sender);
  return {
    token: TOKEN, autostart: AUTOSTART, hz: displayHz(w), screen: FORCE_SCREEN, display: displaySizeFor(w),
    settings: saveSettings({}), role: ROLE, version: app.getVersion(),
  };
});
ipcMain.handle('settings-get', () => saveSettings({}));
ipcMain.handle('settings-save', (e, patch) => saveSettings(patch || {}));
ipcMain.handle('extensions-list', () => extensionList());
ipcMain.handle('extension-add', async e => {
  const w = BrowserWindow.fromWebContents(e.sender);
  const res = await dialog.showOpenDialog(w && !w.isDestroyed() ? w : undefined, {
    title: 'Папка расширения Chrome', properties: ['openDirectory'],
  });
  if (res.canceled || !res.filePaths || !res.filePaths[0]) return { ok: false, canceled: true };
  const dir = res.filePaths[0];
  await loadExtDir(dir);
  const st = saveSettings({});
  const list = Array.isArray(st.extensions) ? st.extensions.slice() : [];
  if (!list.includes(dir)) list.push(dir);
  saveSettings({ extensions: list });
  return { ok: true, list: extensionList() };
});
ipcMain.handle('extension-remove', async (e, dir) => {
  const abs = path.resolve(String(dir || ''));
  const info = loadedExt.get(abs);
  if (info && info.id) {
    try {
      const ses = webSession();
      const exts = ses.extensions;
      if (exts && typeof exts.removeExtension === 'function') exts.removeExtension(info.id);
      else ses.removeExtension(info.id);
    } catch {}
  }
  loadedExt.delete(abs);
  const st = saveSettings({});
  saveSettings({ extensions: (st.extensions || []).filter(p => path.resolve(p) !== abs) });
  return extensionList();
});
ipcMain.handle('detect-vpn', () => detectVpn());

ipcMain.handle('win-state', e => {
  const w = BrowserWindow.fromWebContents(e.sender);
  if (!w || w.isDestroyed()) return null;
  return {
    full: w.isFullScreen(), ontop: w.isAlwaysOnTop(), min: w.isMinimized(), vis: w.isVisible(),
    focus: w.isFocused(), bounds: w.getBounds(), content: w.getContentBounds(),
  };
});

ipcMain.handle('list-sources', () => listSources());

ipcMain.handle('select-source', async (e, payload) => {
  if (!payload || !payload.id) {
    captureMode = 'webview';
    selectedSourceId = null;
    return { ok: true, mode: captureMode };
  }
  if (!cachedSources.some(s => s.id === payload.id)) await listSources();
  const src = cachedSources.find(s => s.id === payload.id);
  if (!src) return { ok: false, error: 'Источник не найден' };
  captureMode = 'window';
  selectedSourceId = payload.id;
  return { ok: true, mode: captureMode };
});

ipcMain.on('allow-control', (e, value) => {
  allowControl = Boolean(value);
});

ipcMain.on('sharing', (e, value) => {
  shareActive = Boolean(value);
  if (value) {
    if (sleepBlocker === null || !powerSaveBlocker.isStarted(sleepBlocker)) {
      sleepBlocker = powerSaveBlocker.start('prevent-display-sleep');
    }
  } else {
    if (sleepBlocker !== null) {
      try { powerSaveBlocker.stop(sleepBlocker); } catch {}
      sleepBlocker = null;
    }
    // Показ закончился — можно тихо доустановить скачанное обновление.
    tryInstallPendingUpdate();
  }
});

ipcMain.on('choose-host', () => {
  startSignalHub();
  createHostWindow();
  if (indexWin && !indexWin.isDestroyed()) indexWin.close();
});

ipcMain.on('choose-guest', async (e, raw) => {
  const payload = raw && typeof raw === 'object' ? raw : { code: raw };
  const code = normalizeCode(payload.code);
  if (!code) return;
  const name = String(payload.name || '').trim().slice(0, 32) || 'Гость';
  const signalUrl = await discoverHost(code);
  createGuestWindow(code, name, signalUrl);
  if (indexWin && !indexWin.isDestroyed()) indexWin.close();
});

ipcMain.on('copy', (e, text) => clipboard.writeText(String(text || '')));

function setFullscreenForSender(e, want) {
  return new Promise(resolve => {
    const w = BrowserWindow.fromWebContents(e.sender);
    if (!w || w.isDestroyed()) return resolve(false);
    if (w.isFullScreen() === want) return resolve(true);
    let done = false;
    const finish = ok => {
      if (done) return;
      done = true;
      clearTimeout(t);
      w.removeListener('enter-full-screen', onEnter);
      w.removeListener('leave-full-screen', onLeave);
      resolve(ok);
    };
    const onEnter = () => finish(true);
    const onLeave = () => finish(true);
    w.on('enter-full-screen', onEnter);
    w.on('leave-full-screen', onLeave);
    const t = setTimeout(() => finish(w.isFullScreen() === want), 1500);
    if (want) {
      // Свёрнутое или фоновое окно Windows не разворачивает корректно — сначала показываем
      try {
        if (w.isMinimized()) w.restore();
        w.show();
        w.focus();
      } catch {}
    }
    w.setFullScreen(want);
  });
}

ipcMain.handle('set-fullscreen', (e, on) => setFullscreenForSender(e, Boolean(on)));

ipcMain.handle('toggle-fullscreen', e => {
  const w = BrowserWindow.fromWebContents(e.sender);
  if (!w || w.isDestroyed()) return Promise.resolve(false);
  return setFullscreenForSender(e, !w.isFullScreen());
});

function registerView(id) {
  const wc = webContents.fromId(id);
  if (!wc) return null;
  wc.setWindowOpenHandler(({ url }) => {
    if (hostWin && !hostWin.isDestroyed()) hostWin.webContents.send('open-url-in-tab', url);
    return { action: 'deny' };
  });
  wc.on('destroyed', () => { if (viewContents === wc) viewContents = null; });
  return wc;
}
ipcMain.on('webview-ready', (e, id) => {
  const wc = registerView(id);
  if (wc) viewContents = wc;
});
ipcMain.on('active-webview', (e, id) => {
  const wc = registerView(id) || webContents.fromId(id);
  if (wc) {
    viewContents = wc;
    try { wc.focus(); } catch {}
  }
});

ipcMain.on('view-resized', (e, size) => {
  if (size && size.w > 0 && size.h > 0) {
    viewSize = { w: Math.round(size.w), h: Math.round(size.h) };
  }
});

ipcMain.on('guest-input', (e, msg) => applyGuestInput(msg));

// ---------------------------------------------------------------------------
// Сессия: нормальный User-Agent и захват webview/окна со звуком

const YANDEX_QUIET_JS = (() => {
  try { return fs.readFileSync(path.join(__dirname, 'yandex-quiet.js'), 'utf8'); } catch { return ''; }
})();
let yandexQuietBound = false;
function bindYandexQuiet() {
  if (yandexQuietBound) return;
  yandexQuietBound = true;
  app.on('web-contents-created', (e, contents) => {
    try {
      if (contents.getType() !== 'webview') return;
    } catch { return; }
    const run = () => {
      if (!YANDEX_QUIET_JS) return;
      contents.executeJavaScript(YANDEX_QUIET_JS, false).catch(() => {});
    };
    contents.on('dom-ready', run);
    contents.on('did-navigate-in-page', run);
  });
}

function handleWillDownload(event, item) {
    const name = item.getFilename();
    let savePath = '';
    if (process.env.SB_QA_DOWNLOAD_DIR) {
      try { fs.mkdirSync(process.env.SB_QA_DOWNLOAD_DIR, { recursive: true }); } catch {}
      savePath = path.join(process.env.SB_QA_DOWNLOAD_DIR, name);
    } else {
      const opts = { title: 'Сохранить файл', defaultPath: path.join(app.getPath('downloads'), name) };
      const parent = hostWin && !hostWin.isDestroyed() ? hostWin : undefined;
      savePath = parent ? dialog.showSaveDialogSync(parent, opts) : dialog.showSaveDialogSync(opts);
    }
    if (!savePath) {
      item.cancel();
      if (hostWin && !hostWin.isDestroyed()) hostWin.webContents.send('download-done', { name, state: 'cancelled' });
      return;
    }
    item.setSavePath(savePath);
    item.once('done', (e, state) => {
      if (hostWin && !hostWin.isDestroyed()) hostWin.webContents.send('download-done', { name, path: savePath, state });
    });
  }

function setupSession() {
  const ses = session.defaultSession;
  const ua = ses.getUserAgent()
    .replace(/\sElectron\/[\d.]+/i, '')
    .replace(/\sshared-browser\/[\d.]+/i, '')
    .replace(/\s{2,}/g, ' ');
  ses.setUserAgent(ua);

  ses.setPermissionRequestHandler((wc, permission, callback) => callback(true));
  ses.setPermissionCheckHandler(() => true);

  ses.on('will-download', handleWillDownload);

  ses.setDisplayMediaRequestHandler(async (request, callback) => {
    if (captureMode === 'window' && selectedSourceId) {
      try {
        if (!cachedSources.some(s => s.id === selectedSourceId)) await listSources();
        const src = cachedSources.find(s => s.id === selectedSourceId);
        if (src) {
          callback({ video: src, audio: 'loopback' });
          return;
        }
      } catch (err) {
        console.error('window capture:', err);
      }
    }
    const wc = viewContents;
    if (wc && !wc.isDestroyed()) {
      try {
        const frame = wc.mainFrame;
        callback({ video: frame, audio: frame, enableLocalEcho: true });
        return;
      } catch (err) {
        console.error('display media handler:', err);
      }
    }
    callback(null);
  });

  // Сессия вкладок: тот же UA, права и скачивания; захват экрана сайтам не нужен.
  const web = webSession();
  web.setUserAgent(ua);
  web.setPermissionRequestHandler((wc, permission, callback) => callback(true));
  web.setPermissionCheckHandler(() => true);
  web.on('will-download', handleWillDownload);
  web.setDisplayMediaRequestHandler((request, callback) => callback(null));
}

// ---------------------------------------------------------------------------
// Запуск

bindYandexQuiet();

app.whenReady().then(async () => {
  Menu.setApplicationMenu(null);
  setupSession();
  await loadSavedExtensions();
  if (ROLE !== 'guest') {
    vpn = createVpn({ partition: WEB_PARTITION, getSettings: loadSettings, saveSettings });
    vpn.init();
  }

  const argv = process.argv.slice(1);
  const guestIdx = argv.indexOf('--guest');
  const guestCode = guestIdx >= 0 ? normalizeCode(argv[guestIdx + 1]) : null;
  const nameArg = argv.find(a => a.startsWith('--name='));
  const guestName = nameArg ? nameArg.split('=').slice(1).join('=') : 'Гость';

  if (argv.includes('--host')) {
    startSignalHub();
    createHostWindow();
  } else if (guestCode) {
    const signalUrl = await discoverHost(guestCode);
    createGuestWindow(guestCode, guestName, signalUrl);
  } else {
    createIndexWindow();
  }

  if (process.env.SB_QA_NO_AUTO_UPDATE !== '1') {
    setTimeout(autoUpdateTick, 8000);
    setInterval(autoUpdateTick, 6 * 60 * 60 * 1000);
  }

  console.log('ROOM', TOKEN);
});

app.on('window-all-closed', () => app.quit());
