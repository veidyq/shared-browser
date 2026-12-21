'use strict';

const { ipcRenderer } = require('electron');

const $ = id => document.getElementById(id);
let webview = $('view');
const addr = $('addr');
const backBtn = $('back');
const fwdBtn = $('fwd');
const reloadBtn = $('reload');
const sourceBtn = $('source-btn');
const shareBtn = $('share-btn');
const kickBtn = $('kick-btn');
const invite = $('invite');
const copyBtn = $('copy-btn');
const controlToggle = $('control-toggle');
const dot = $('dot');
const statusText = $('status-text');
const modal = $('modal');
const sourcesEl = $('sources');
const modalClose = $('modal-close');
const sourcesRefresh = $('sources-refresh');
const tabsListEl = $('tabs-list');
const tabAddBtn = $('tab-add');
const guestsRow = $('guests-row');
const guestListEl = $('guest-list');
const settingsBtn = $('settings-btn');
const settingsModal = $('settings-modal');
const settingsClose = $('settings-close');
const setCodec = $('set-codec');
const setFps = $('set-fps');
const setOverlay = $('set-overlay');
const setBitrate = $('set-bitrate');
const setWarn = $('set-warn');
const extList = $('ext-list');
const extAdd = $('ext-add');
const statsEl = $('stats');
const warnEl = $('warn');
const warnText = $('warn-text');
const warnAction = $('warn-action');
const warnDismiss = $('warn-dismiss');
const toastEl = $('toast');
const updateVersion = $('update-version');
const updateStatus = $('update-status');
const updateCheckBtn = $('update-check');
const updateInstallBtn = $('update-install');
const setVpn = $('set-vpn');
const vpnUrl = $('vpn-url');
const vpnNode = $('vpn-node');
const vpnRefresh = $('vpn-refresh');
const vpnStatus = $('vpn-status');

const SIGNAL_BROKERS = [
  'wss://broker.emqx.io:8084/mqtt',
  'wss://broker.hivemq.com:8884/mqtt',
];
const SIGNAL_WS = 'ws://127.0.0.1:47610';

const ICE_SERVERS = [
  { urls: 'stun:stun.l.google.com:19302' },
  { urls: 'stun:stun.cloudflare.com:3478' }
];

function pcConfig() {
  // QA-хук: через window.__QA_ICE тест может направить WebRTC через локальный
  // эмулятор плохой сети. В обычной работе всегда прямой ICE_SERVERS.
  if (typeof window !== 'undefined' && window.__QA_ICE) {
    return Object.assign({ iceCandidatePoolSize: 2 }, window.__QA_ICE);
  }
  return { iceServers: ICE_SERVERS, iceCandidatePoolSize: 2 };
}

// Битрейт видео: жёсткого потолка нет (решение пользователя) — упираемся только в канал.
const MAX_VIDEO_BITRATE = 300000000;
const MAX_VIDEO_BITRATE_KBPS = 300000;
const START_VIDEO_BITRATE_KBPS = 8000;
const MIN_VIDEO_BITRATE_KBPS = 2000;
const MAX_GUESTS = 5;
const GUEST_COLORS = ['#ffd23f', '#5eead4', '#f9a8d4', '#93c5fd', '#fdba74'];

function addBitrateFmtp(sdp) {
  const extra = `x-google-start-bitrate=${START_VIDEO_BITRATE_KBPS};x-google-max-bitrate=${MAX_VIDEO_BITRATE_KBPS};x-google-min-bitrate=${MIN_VIDEO_BITRATE_KBPS}`;
  return String(sdp || '').split(/\r?\n/).map(line => {
    if (!line.startsWith('a=fmtp:')) return line;
    const isH264High = /profile-level-id=64[0-9a-f]{4}/i.test(line);
    const isH265Main = /profile-id=1(?:;|$)/i.test(line);
    if (!isH264High && !isH265Main) return line;
    if (/x-google-start-bitrate/i.test(line)) return line;
    return line + ';' + extra;
  }).join('\r\n');
}

let token = '';
let topicToHost = '';
let topicToGuest = '';
let clients = [];
let onlineClients = new Set();
let ws = null;
let wsOnline = false;
let wsRetryTimer = 0;
let signalOnline = false;

const guests = new Map(); // sid -> { sid, name, pc, dc, audioDc, allowControl, color, ... }
let guestColorIdx = 0;
let stream = null;
let sharing = false;
let hostHz = 100;
let stageW = 1920;
let stageH = 1080;
let captureKind = 'webview'; // 'webview' | 'window'
let blocked = false;
let viewReady = false;
let msgSeq = 0;
const seenIds = new Set();
let settings = { overlay: true, codec: 'auto', maxBitrate: 0, warnChannel: true, fpsLimit: 0 };
let appVersion = '1.0.0';
let vpnSuspected = false;
let audioTapCtx = null;
let audioTapNode = null;
let audioTapSrc = null;
let audioTapGain = null;
let refreshTimer = 0;
let refreshPromise = null;
let refreshPending = false;
let refreshQueued = false;

// ---------------------------------------------------------------------------
// Статус и список гостей

function setStatus(text, kind) {
  statusText.textContent = text;
  dot.className = kind || '';
}

function guestsWord(n) {
  if (n % 10 === 1 && n % 100 !== 11) return 'гость';
  if (n % 10 >= 2 && n % 10 <= 4 && (n % 100 < 10 || n % 100 >= 20)) return 'гостя';
  return 'гостей';
}

function idleStatus() {
  if (sharing) return;
  if (!signalOnline) {
    setStatus('Переподключаюсь…', 'wait');
  } else if (guests.size > 0) {
    setStatus(guests.size + ' ' + guestsWord(guests.size) + ' на связи', 'wait');
  } else {
    setStatus('Готово', '');
  }
}

function refreshShareStatus() {
  if (!sharing) return;
  const all = [...guests.values()];
  const n = all.length;
  const live = all.filter(g => g.dc && g.dc.readyState === 'open').length;
  if (captureKind === 'window') {
    setStatus(n ? 'Показываю окно, смотрят: ' + n : 'Жду гостя…', n ? 'on' : 'wait');
    return;
  }
  if (!live) {
    setStatus(n ? 'Подключаюсь…' : 'Жду гостя…', 'wait');
    return;
  }
  setStatus('Смотрят: ' + live + (n !== live ? ' из ' + n : ''), 'on');
}

function renderGuests() {
  const has = guests.size > 0;
  guestsRow.classList.toggle('visible', has);
  kickBtn.classList.toggle('visible', has);
  guestListEl.textContent = '';
  for (const g of guests.values()) {
    const chip = document.createElement('div');
    chip.className = 'guest-chip';
    const cd = document.createElement('span');
    cd.className = 'g-color';
    cd.style.background = g.color;
    const nm = document.createElement('span');
    nm.className = 'g-name';
    nm.textContent = g.name;
    const lab = document.createElement('label');
    const cb = document.createElement('input');
    cb.type = 'checkbox';
    cb.checked = Boolean(g.allowControl);
    cb.title = 'Управление';
    cb.setAttribute('aria-label', 'Разрешить управление');
    cb.addEventListener('change', () => setGuestControl(g.sid, cb.checked));
    lab.appendChild(cb);
    const kick = document.createElement('button');
    kick.className = 'g-kick';
    kick.title = 'Отключить гостя';
    kick.textContent = '×';
    kick.addEventListener('click', () => kickGuest(g.sid));
    chip.appendChild(cd);
    chip.appendChild(nm);
    chip.appendChild(lab);
    chip.appendChild(kick);
    guestListEl.appendChild(chip);
  }
  updateRoomUi();
}

function updateRoomUi() {
  sourceBtn.classList.toggle('active', captureKind === 'window');
}

function nextId() {
  msgSeq++;
  return 'h-' + Date.now().toString(36) + '-' + msgSeq;
}

function sendToGuest(g, msg) {
  if (!g || !g.dc || g.dc.readyState !== 'open') return false;
  try { g.dc.send(JSON.stringify(msg)); return true; } catch { return false; }
}

function broadcastGuests(msg) {
  for (const g of guests.values()) sendToGuest(g, msg);
}

// ---------------------------------------------------------------------------
// Сигналинг: локальный WebSocket-хаб на ПК хоста + MQTT-брокеры резервом

function refreshSignal() {
  const was = signalOnline;
  signalOnline = wsOnline || onlineClients.size > 0;
  if (signalOnline === was) return;
  if (!sharing) idleStatus();
  if (signalOnline && sharing && !blocked) {
    for (const g of guests.values()) if (!g.pc) negotiate(g);
  }
}

function publish(obj) {
  if (!signalOnline) return false;
  obj.id = obj.id || nextId();
  obj.from = 'h';
  obj.v = 3;
  let any = false;
  if (ws && ws.readyState === WebSocket.OPEN) {
    try { ws.send(JSON.stringify(obj)); any = true; } catch {}
  }
  for (const c of clients) {
    if (onlineClients.has(c) && c.publish(topicToGuest, obj)) any = true;
  }
  return any;
}

function initWs() {
  if (ws && (ws.readyState === WebSocket.OPEN || ws.readyState === WebSocket.CONNECTING)) return;
  let sock;
  try { sock = new WebSocket(SIGNAL_WS); } catch { wsRetryTimer = setTimeout(initWs, 1500); return; }
  ws = sock;
  sock.onopen = () => {
    if (ws !== sock) return;
    wsOnline = true;
    try { sock.send(JSON.stringify({ type: 'join', role: 'host', room: token, sid: 'host' })); } catch {}
    refreshSignal();
  };
  sock.onmessage = ev => {
    if (ws !== sock) return;
    let m;
    try { m = JSON.parse(ev.data); } catch { return; }
    onSignal(m);
  };
  sock.onclose = () => {
    if (ws !== sock) return;
    ws = null;
    wsOnline = false;
    refreshSignal();
    wsRetryTimer = setTimeout(initWs, 1500);
  };
  sock.onerror = () => { try { sock.close(); } catch {} };
}

function initMqtt() {
  topicToHost = 'sb/v2/' + token + '/g2h';
  topicToGuest = 'sb/v2/' + token + '/h2g';

  SIGNAL_BROKERS.forEach((url, i) => {
    const c = new MqttLite({
      brokers: [url],
      clientId: 'sbh-' + token + '-' + i + '-' + Math.random().toString(16).slice(2, 8),
      onStatus: (kind) => {
        if (kind === 'online') onlineClients.add(c);
        else onlineClients.delete(c);
        refreshSignal();
      },
      onMessage: (topic, text) => {
        if (topic !== topicToHost) return;
        let m;
        try { m = JSON.parse(text); } catch { return; }
        onSignal(m);
      },
    });
    c.subscribe(topicToHost);
    c.start();
    clients.push(c);
  });
}

function initSignal() {
  initWs();
  initMqtt();
}

function findGuest(msg) {
  const sid = typeof msg.sid === 'string' ? msg.sid : '';
  if (sid && guests.has(sid)) return guests.get(sid);
  if (!sid) {
    if (guests.has('legacy')) return guests.get('legacy');
    if (guests.size === 1) return guests.values().next().value;
  }
  return null;
}

function onSignal(m) {
  if (!m || typeof m !== 'object') return;
  if (m.from === 'h') return;
  if (m.id) {
    if (seenIds.has(m.id)) return;
    seenIds.add(m.id);
    if (seenIds.size > 500) {
      const first = seenIds.values().next().value;
      seenIds.delete(first);
    }
  }

  if (m.type === 'hello') {
    const sid = typeof m.sid === 'string' && m.sid ? m.sid : 'legacy';
    let g = guests.get(sid);
    const now = Date.now();
    if (!g) {
      if (guests.size >= MAX_GUESTS) {
        publish({ type: 'full', to: sid, sid });
        return;
      }
      g = {
        sid,
        name: String(m.name || 'Гость').trim().slice(0, 32) || 'Гость',
        pc: null, dc: null, audioDc: null,
        allowControl: controlToggle.checked,
        color: GUEST_COLORS[guestColorIdx++ % GUEST_COLORS.length],
        lastHelloAt: now, createdAt: 0, offerPublished: false,
        localPendingIce: [], pendingCandidates: [],
        capBitrate: 0, lastAvail: 0, stats: null,
      };
      guests.set(sid, g);
      if (activeTab) {
        try { activeTab.view.send('sb-guest-joined', { name: g.name }); } catch {}
      }
      renderGuests();
      sendControlState(g);
    } else {
      g.lastHelloAt = now;
      const nm = String(m.name || '').trim().slice(0, 32);
      if (nm && nm !== g.name) { g.name = nm; renderGuests(); }
    }
    if (!sharing) { if (!blocked) idleStatus(); return; }
    if (blocked) return;
    if (m.reconnect && g.pc) {
      closePeer(g);
      negotiate(g);
    } else if (!g.pc) negotiate(g);
    else if (g.pc.connectionState === 'failed') { closePeer(g); negotiate(g); }
    else if (g.pc.connectionState !== 'connected' && now - g.createdAt > 6000) {
      closePeer(g);
      negotiate(g);
    }
    return;
  }

  if (m.type === 'answer') {
    const g = findGuest(m);
    if (!g || !g.pc || !m.sdp || g.pc.signalingState !== 'have-local-offer') return;
    const localPc = g.pc;
    localPc.setRemoteDescription(m.sdp).then(() => {
      if (g.pc !== localPc) return;
      const queued = g.pendingCandidates.splice(0);
      queued.forEach(c => { localPc.addIceCandidate(c).catch(() => {}); });
    }).catch(err => console.error('answer:', err));
    return;
  }

  if (m.type === 'ice') {
    if (!m.candidate) return;
    const g = findGuest(m);
    if (!g) return;
    if (g.pc && g.pc.remoteDescription) g.pc.addIceCandidate(m.candidate).catch(() => {});
    else if (g.pc) g.pendingCandidates.push(m.candidate);
    return;
  }

  if (m.type === 'bye') {
    const g = findGuest(m);
    if (g) {
      closePeer(g);
      guests.delete(g.sid);
      cursors.delete(g.sid);
      renderGuests();
      refreshShareStatus();
      idleStatus();
    }
    return;
  }

  if (m.type === 'lower') {
    const g = findGuest(m);
    if (g) lowerGuest(g);
    return;
  }
}

// ---------------------------------------------------------------------------
// WebRTC на каждого гостя

function clearTimers() {}

function closePeer(g) {
  if (!g) return;
  if (g.dc) { try { g.dc.close(); } catch {} }
  if (g.audioDc) { try { g.audioDc.close(); } catch {} }
  if (g.pc) { try { g.pc.close(); } catch {} }
  g.dc = null;
  g.audioDc = null;
  g.pc = null;
  g.createdAt = 0;
  g.offerPublished = false;
  g.localPendingIce = [];
  g.pendingCandidates = [];
  g.connected = false;
}

function closeAllPeers() {
  for (const g of guests.values()) closePeer(g);
}

function handleLost(g) {
  if (!g) return;
  closePeer(g);
  if (sharing) {
    refreshShareStatus();
    setStatus('Связь потеряна — переподключаюсь…', 'err');
  }
}

function setGuestCap(g, cap) {
  g.capBitrate = Math.max(500000, Math.round(cap));
  applySenderParams(g);
}

function effectiveCap(g) {
  let cap = MAX_VIDEO_BITRATE;
  if (settings.maxBitrate > 0) cap = Math.min(cap, settings.maxBitrate);
  if (g && g.capBitrate > 0) cap = Math.min(cap, g.capBitrate);
  return cap;
}

function captureFps() {
  const limit = Number(settings.fpsLimit) || 0;
  const base = hostHz > 0 ? hostHz : 60;
  return Math.max(24, limit > 0 ? Math.min(base, limit) : base);
}

function applySenderParams(g) {
  if (!g || !g.pc) return;
  const sender = g.pc.getSenders().find(s => s.track && s.track.kind === 'video');
  if (!sender) return;
  try {
    const params = sender.getParameters();
    if (!params.encodings || !params.encodings.length) params.encodings = [{}];
    params.encodings[0].maxFramerate = captureFps();
    params.encodings[0].maxBitrate = effectiveCap(g);
    params.degradationPreference = 'maintain-resolution';
    sender.setParameters(params).catch(() => {});
  } catch {}
}

function lowerGuest(g) {
  const avail = g.lastAvail && g.lastAvail > 0 ? g.lastAvail : 0;
  const currentCap = effectiveCap(g);
  const nextCap = avail > 0 ? Math.max(1500000, Math.round(avail * 0.7)) : Math.max(1500000, Math.round(currentCap * 0.6));
  setGuestCap(g, Math.min(currentCap, nextCap));
  hideWarn();
  showToast('Битрейт для гостя «' + g.name + '» снижен до ' + Math.round(effectiveCap(g) / 1e6) + ' Мбит/с');
  for (const other of guests.values()) {
    if (other !== g) sendToGuest(other, { type: 'info', text: 'Гость «' + g.name + '» снизил качество себе' });
  }
}

function applyCodecPrefs(pc) {
  try {
    const vt = pc.getTransceivers().find(t => t.sender && t.sender.track && t.sender.track.kind === 'video');
    if (!vt || !vt.setCodecPreferences || !RTCRtpSender.getCapabilities) return;
    const caps = RTCRtpSender.getCapabilities('video');
    if (!caps || !caps.codecs) return;
    const h265 = caps.codecs.filter(c => /H265/i.test(c.mimeType));
    const h264 = caps.codecs.filter(c => /H264/i.test(c.mimeType));
    const rest = caps.codecs.filter(c => !/H265/i.test(c.mimeType) && !/H264/i.test(c.mimeType));
    const rank = c => {
      const m = /profile-level-id=([0-9a-f]{6})/i.exec(c.sdpFmtpLine || '');
      const p = m ? parseInt(m[1].slice(0, 2), 16) : 0;
      const pr = p === 0x64 ? 0 : p === 0x4d ? 1 : p === 0x42 ? 2 : 3;
      const pm = /packetization-mode=(\d)/.exec(c.sdpFmtpLine || '');
      const pmo = pm && pm[1] !== '1' ? 1 : 0;
      return pr * 10 + pmo;
    };
    h264.sort((a, b) => rank(a) - rank(b));
    let prefs;
    const codecChoice = window.__QA_CODEC || settings.codec;
    if (codecChoice === 'h265') prefs = h265.concat(rest, h264);
    else if (codecChoice === 'h264') prefs = h264.concat(rest, h265);
    else prefs = h265.concat(h264, rest);
    if (prefs.length) vt.setCodecPreferences(prefs);
  } catch (err) {
    console.warn('codec prefs:', err);
  }
}

async function negotiate(g) {
  if (!g || !stream || !signalOnline || blocked) return;
  const now = Date.now();
  if (g.negotiating && now - g.negotiating < 800) return;
  g.negotiating = now;

  closePeer(g);
  clearInk();
  const localPc = new RTCPeerConnection(pcConfig());
  g.pc = localPc;
  g.createdAt = now;

  for (const track of stream.getTracks()) {
    if (track.kind === 'video') localPc.addTrack(track, stream);
  }
  applyCodecPrefs(localPc);

  const localDc = localPc.createDataChannel('input', { ordered: true });
  g.dc = null;
  const localAudioDc = localPc.createDataChannel('audio', { ordered: false, maxRetransmits: 0 });
  g.audioDc = null;
  localAudioDc.onopen = () => { if (g.pc === localPc) g.audioDc = localAudioDc; };
  localAudioDc.onclose = () => { if (g.audioDc === localAudioDc) g.audioDc = null; };

  localDc.onopen = () => {
    if (g.pc !== localPc) return;
    g.dc = localDc;
    g.connected = true;
    sendControlState(g);
    refreshShareStatus();
    sendCursors(g);
  };
  localDc.onclose = () => {
    if (g.dc === localDc) g.dc = null;
    if (g.pc === localPc && sharing) refreshShareStatus();
  };
  localDc.onmessage = ev => {
    let msg;
    try { msg = JSON.parse(ev.data); } catch { return; }
    if (!msg || typeof msg !== 'object') return;
    if (msg.t === 'avping') {
      try {
        if (g.dc && g.dc.readyState === 'open') {
          g.dc.send(JSON.stringify({ t: 'avpong', id: msg.id, t0: msg.t0, t1: Date.now() }));
        }
      } catch {}
      return;
    }
    if (msg.t === 'a') {
      if (g.allowControl && captureKind === 'webview' && !blocked) handleInk(msg, g);
      return;
    }
    if (msg.t === 'cur') {
      handleGuestCursor(g, msg);
      return;
    }
    if (msg.type === 'display') return;
    if (msg.type === 'lower') {
      lowerGuest(g);
      return;
    }
    if (g.allowControl && captureKind === 'webview' && !blocked) {
      ipcRenderer.send('guest-input', msg);
    }
  };

  g.offerPublished = false;
  g.localPendingIce = [];
  localPc.onicecandidate = ev => {
    if (!ev.candidate || g.pc !== localPc) return;
    if (g.offerPublished) publish({ type: 'ice', candidate: ev.candidate, to: g.sid, sid: g.sid });
    else g.localPendingIce.push(ev.candidate);
  };
  localPc.onconnectionstatechange = () => {
    if (g.pc !== localPc) return;
    const st = localPc.connectionState;
    if (st === 'connected') {
      g.connected = true;
      refreshShareStatus();
    } else if (st === 'failed') {
      handleLost(g);
    } else if (st === 'disconnected') {
      if (sharing) setStatus('Связь потеряна — переподключаюсь…', 'err');
      setTimeout(() => {
        if (g.pc === localPc && localPc.connectionState === 'disconnected') handleLost(g);
      }, 5000);
    }
  };

  try {
    const offer = await localPc.createOffer();
    offer.sdp = addBitrateFmtp(offer.sdp);
    await localPc.setLocalDescription(offer);
    if (g.pc !== localPc) return;
    publish({
      type: 'offer',
      to: g.sid,
      sid: g.sid,
      sdp: { type: localPc.localDescription.type, sdp: localPc.localDescription.sdp },
    });
    g.offerPublished = true;
    for (const c of g.localPendingIce.splice(0)) {
      publish({ type: 'ice', candidate: c, to: g.sid, sid: g.sid });
    }
    applySenderParams(g);
  } catch (err) {
    console.error('negotiate:', err);
    handleLost(g);
  }
}

// ---------------------------------------------------------------------------
// Навигация и вкладки

function normalizeUrl(raw) {
  const u = String(raw || '').trim();
  if (!u) return null;
  if (/^[a-z][a-z0-9+.-]*:/i.test(u)) {
    if (!/^(https?|file):/i.test(u)) return null;
    return u;
  }
  if (!/\s/.test(u) && /\./.test(u) && !u.startsWith('.')) return 'https://' + u;
  return 'https://ya.ru/search/?text=' + encodeURIComponent(u);
}

let tabs = [];
let activeTab = null;
let tabSeq = 0;

function navigate(raw) {
  const u = normalizeUrl(raw);
  if (!u) {
    setStatus('Такой адрес не открыть', 'err');
    return;
  }
  try {
    activeTab.url = u;
    webview.src = u;
    renderTabs();
  } catch (err) {
    setStatus('Ошибка навигации: ' + err.message, 'err');
  }
}

function renderTabs() {
  tabsListEl.textContent = '';
  tabs.forEach(tab => {
    const el = document.createElement('div');
    el.className = 'tab' + (tab === activeTab ? ' active' : '');
    el.title = tab.title || tab.url || '';
    const title = document.createElement('span');
    title.className = 'tab-title';
    title.textContent = tab.title || 'Новая вкладка';
    const close = document.createElement('button');
    close.className = 'tab-close';
    close.title = 'Закрыть вкладку';
    close.textContent = '×';
    close.addEventListener('click', e => { e.stopPropagation(); closeTab(tab.id); });
    el.appendChild(title);
    el.appendChild(close);
    el.addEventListener('click', () => switchTab(tab.id));
    tabsListEl.appendChild(el);
  });
}

function wireWebview(wv, tab) {
  wv.addEventListener('dom-ready', () => {
    tab.ready = true;
    if (tab === activeTab) {
      viewReady = true;
      shareBtn.disabled = false;
      try { ipcRenderer.send('active-webview', wv.getWebContentsId()); } catch {}
      sendSize();
      // Новая страница: перезахватываем фрейм, чтобы плеер и звук на ней
      // попали в поток без остановки показа.
      if (sharing) scheduleRefresh('dom-ready', 180);
    }
    if (tab.url && /^https?:/i.test(tab.url)) {
      try { wv.send('sb-apply-settings', { codec: settings.codec, extensions: true }); } catch {}
    }
  });
  wv.addEventListener('did-start-loading', () => {
    if (tab === activeTab && !sharing) setStatus('Загружаю…', 'wait');
  });
  wv.addEventListener('did-stop-loading', () => {
    if (tab === activeTab) {
      if (!sharing) idleStatus();
      else scheduleRefresh('stop-loading', 200);
      renderTabs();
    }
  });
  wv.addEventListener('did-navigate', e => {
    tab.url = e.url;
    if (tab === activeTab) { addr.value = e.url; clearInk(); }
    renderTabs();
  });
  wv.addEventListener('did-navigate-in-page', e => {
    if (e.isMainFrame) {
      tab.url = e.url;
      if (tab === activeTab) addr.value = e.url;
      renderTabs();
    }
  });
  wv.addEventListener('page-title-updated', e => {
    tab.title = e.title;
    renderTabs();
    if (tab === activeTab) document.title = e.title + ' — показываю';
  });
  wv.addEventListener('did-fail-load', e => {
    if (tab === activeTab && e.isMainFrame && e.errorCode !== -3) {
      setStatus('Не загрузилось: ' + e.errorDescription, 'err');
    }
  });
  wv.addEventListener('crashed', () => {
    if (tab === activeTab) {
      setStatus('Страница упала — нажми «Обновить»', 'err');
      if (sharing) scheduleRefresh('crashed', 300);
    }
  });
}

function createTab(url, existingView) {
  const view = existingView || document.createElement('webview');
  const tab = {
    id: 'tab-' + (++tabSeq),
    view,
    title: '',
    url: url || 'https://ya.ru',
    ready: Boolean(existingView),
  };
  if (!existingView) {
    view.className = 'tab-view';
    view.setAttribute('partition', 'persist:web');
    view.setAttribute('allowpopups', '');
    view.src = tab.url;
    document.body.insertBefore(view, document.body.firstChild);
  } else {
    view.classList.add('tab-view');
  }
  wireWebview(view, tab);
  tabs.push(tab);
  return tab;
}

function switchTab(id) {
  const tab = tabs.find(t => t.id === id);
  if (!tab || tab === activeTab) return;
  const prev = activeTab;
  if (prev) prev.view.classList.add('hidden');
  tab.view.classList.remove('hidden');
  activeTab = tab;
  webview = tab.view;
  addr.value = tab.url || '';
  document.title = (tab.title || 'Shared Browser') + ' — показываю';
  viewReady = Boolean(tab.ready);
  shareBtn.disabled = !viewReady;
  try { ipcRenderer.send('active-webview', tab.view.getWebContentsId()); } catch {}
  renderTabs();
  clearInk();
  if (sharing && captureKind === 'webview') scheduleRefresh('tab', 100);
}

async function closeTab(id) {
  const idx = tabs.findIndex(t => t.id === id);
  if (idx < 0) return;
  const tab = tabs[idx];
  if (tabs.length === 1) {
    tab.url = 'https://ya.ru';
    tab.title = '';
    tab.view.src = tab.url;
    return;
  }
  const wasActive = tab === activeTab;
  tabs.splice(idx, 1);
  try { tab.view.remove(); } catch {}
  if (wasActive) {
    const next = tabs[Math.max(0, idx - 1)];
    activeTab = null;
    next.view.classList.remove('hidden');
    switchTab(next.id);
  }
  renderTabs();
}

function addTab(url) {
  const tab = createTab(url);
  switchTab(tab.id);
  try { webview.focus(); } catch {}
  return tab;
}

function scheduleRefresh(reason, delay = 120) {
  if (!sharing || captureKind !== 'webview') return;
  clearTimeout(refreshTimer);
  refreshTimer = setTimeout(() => {
    refreshTimer = 0;
    if (!sharing || captureKind !== 'webview') return;
    if (!viewReady) { refreshPending = true; return; }
    if (refreshPromise) { refreshQueued = true; return; }
    refreshPromise = doRefreshCapture(reason).catch(err => {
      console.warn('refresh capture:', err);
    }).finally(() => {
      refreshPromise = null;
      if (refreshQueued && sharing) {
        refreshQueued = false;
        scheduleRefresh('queued', 0);
      }
    });
  }, delay);
}

// Горячая замена захвата: новый фрейм активной вкладки отдаём гостям через
// replaceTrack, соединение, чат и звуковой канал при этом не рвутся.
async function doRefreshCapture(reason) {
  if (!sharing || captureKind !== 'webview') return;
  let s;
  try {
    s = await acquireStream(1);
  } catch (err) {
    console.warn('refresh capture failed (' + reason + '):', err && err.message ? err.message : err);
    refreshPending = true;
    return;
  }
  if (!sharing) {
    for (const t of s.getTracks()) { try { t.stop(); } catch {} }
    return;
  }
  const newVt = s.getVideoTracks()[0];
  if (!newVt) {
    for (const t of s.getTracks()) { try { t.stop(); } catch {} }
    return;
  }
  const old = stream;
  stream = s;
  try { newVt.contentHint = 'motion'; } catch {}
  newVt.addEventListener('ended', () => { if (stream === s) scheduleRefresh('video-ended', 60); });
  const newAt = s.getAudioTracks()[0];
  if (newAt) {
    try { newAt.contentHint = 'music'; } catch {}
    newAt.addEventListener('ended', () => { if (stream === s) scheduleRefresh('audio-ended', 60); });
  }
  for (const g of guests.values()) {
    if (!sharing) break;
    if (!g.pc) continue;
    const senders = g.pc.getSenders().filter(sn => sn.track && sn.track.kind === 'video');
    for (const sn of senders) {
      try { await sn.replaceTrack(newVt); } catch (err) { console.warn('replaceTrack:', err); }
    }
    applySenderParams(g);
  }
  if (!sharing) {
    for (const t of s.getTracks()) { try { t.stop(); } catch {} }
    return;
  }
  if (!window.__QA_NO_AUDIO) await startAudioTap(s);
  if (!sharing) {
    for (const t of s.getTracks()) { try { t.stop(); } catch {} }
    return;
  }
  if (old && old !== s) {
    for (const t of old.getTracks()) { try { t.stop(); } catch {} }
  }
  refreshPending = false;
}

function setupTabs() {
  activeTab = createTab('https://ya.ru', webview);
  activeTab.title = 'Яндекс';
  renderTabs();
  tabAddBtn.addEventListener('click', () => addTab('https://ya.ru'));
  ipcRenderer.on('open-url-in-tab', (e, url) => {
    if (url) addTab(url);
  });
}

// ---------------------------------------------------------------------------
// Показ

async function acquireStream(retries) {
  const constraints = {
    video: {
      width: { ideal: stageW },
      height: { ideal: stageH },
      frameRate: { ideal: captureFps(), max: captureFps() },
    },
    audio: {
      echoCancellation: false,
      noiseSuppression: false,
      autoGainControl: false,
    },
  };
  let lastErr = null;
  for (let i = 0; i <= retries; i++) {
    try {
      return await navigator.mediaDevices.getDisplayMedia(constraints);
    } catch (err) {
      lastErr = err;
      if (i < retries) await new Promise(r => setTimeout(r, 700));
    }
  }
  throw lastErr;
}

// ---------------------------------------------------------------------------
// Звук: сырой PCM в родном формате устройства хоста (частота и все каналы)
// через DataChannel. Заголовок 16 байт: f64 sentAt, u16 rate, u8 channels,
// u8 версия, u32 frames; дальше Int16 interleaved.

const AUDIO_TAP_WORKLET = `
class PcmTap extends AudioWorkletProcessor {
  constructor(options) {
    super();
    const o = (options && options.processorOptions) || {};
    this.rate = o.rate || sampleRate;
    this.ch = Math.max(1, Math.min(8, o.channels || 2));
    // Чанки по 5 мс: меньше задержка звука и ровнее планировщик у гостя.
    this.frames = Math.max(128, Math.round(this.rate / 200));
    this.acc = [];
    for (let c = 0; c < this.ch; c++) this.acc.push(new Int16Array(this.frames));
    this.n = 0;
  }
  process(inputs) {
    const inp = inputs[0];
    if (!inp || !inp.length || !inp[0]) return true;
    const ch = Math.min(this.ch, inp.length);
    const len = inp[0].length;
    for (let i = 0; i < len; i++) {
      for (let c = 0; c < ch; c++) {
        let v = inp[c][i];
        if (v < -1) v = -1; else if (v > 1) v = 1;
        this.acc[c][this.n] = v < 0 ? v * 32768 : v * 32767;
      }
      for (let c = ch; c < this.ch; c++) this.acc[c][this.n] = 0;
      if (++this.n === this.frames) {
        const out = new Int16Array(this.frames * this.ch);
        for (let k = 0; k < this.frames; k++) {
          for (let c = 0; c < this.ch; c++) out[k * this.ch + c] = this.acc[c][k];
        }
        this.port.postMessage({
          buf: out.buffer, rate: this.rate, channels: this.ch, frames: this.frames,
        }, [out.buffer]);
        this.n = 0;
      }
    }
    return true;
  }
}
registerProcessor('pcm-tap', PcmTap);
`;

// Отправка одного PCM-чанка всем гостям. int16 — interleaved Int16Array.
function emitPcm(int16, rate, channels, frames) {
  const targets = [];
  for (const g of guests.values()) {
    if (g.audioDc && g.audioDc.readyState === 'open') targets.push(g.audioDc);
  }
  // sentAt — момент начала чанка на хосте: так метка совпадает с видео-кадром,
  // из которого этот звук был захвачен (чанк копится ~5 мс).
  const sentAt = Date.now() - (frames / rate) * 1000;
  if (!targets.length) return;
  const payload = new Uint8Array(int16.buffer, int16.byteOffset, int16.byteLength);
  const out = new ArrayBuffer(16 + payload.byteLength);
  const dv = new DataView(out);
  dv.setFloat64(0, sentAt, true);
  dv.setUint16(8, rate, true);
  dv.setUint8(10, channels);
  dv.setUint8(11, 2);
  dv.setUint32(12, frames, true);
  new Uint8Array(out, 16).set(payload);
  for (const ch of targets) {
    // Не копим очередь звука при просадке канала: лучше пропустить чанк,
    // чем получить задержку в секунды.
    if (ch.bufferedAmount > 32768) continue;
    try { ch.send(out); } catch {}
  }
}

let audioTapActive = false;
let audioTapReader = null;

// Быстрый путь без AudioContext: читаем AudioData прямо из аудиотрека
// (WebCodecs MediaStreamTrackProcessor). Выходной буфер AudioContext добавлял
// бы к захвату десятки миллисекунд.
async function pumpAudioMstp(reader) {
  let rate = 0, ch = 0, framesPerChunk = 0, acc = null, n = 0, planes = null;
  while (audioTapActive) {
    let r;
    try { r = await reader.read(); } catch { break; }
    if (!r || r.done || !r.value) break;
    const ad = r.value;
    try {
      const nf = ad.numberOfFrames || 0;
      const srcCh = ad.numberOfChannels || 1;
      if (!rate) {
        rate = ad.sampleRate || 48000;
        ch = Math.max(1, Math.min(8, srcCh));
        framesPerChunk = Math.max(128, Math.round(rate / 100));
        acc = [];
        planes = [];
        for (let c = 0; c < ch; c++) { acc.push(new Int16Array(framesPerChunk)); planes.push(new Float32Array(2048)); }
      }
      if (nf > 0) {
        for (let c = 0; c < ch; c++) {
          if (planes[c].length < nf) planes[c] = new Float32Array(nf);
          try { ad.copyTo(planes[c], { planeIndex: Math.min(c, srcCh - 1), frameCount: nf, format: 'f32-planar' }); }
          catch { planes[c].fill(0, 0, nf); }
        }
        let off = 0;
        while (off < nf) {
          const take = Math.min(nf - off, framesPerChunk - n);
          for (let c = 0; c < ch; c++) {
            const a = acc[c], f = planes[c];
            for (let i = 0; i < take; i++) {
              let v = f[off + i];
              if (!(v >= -1)) v = v < -1 ? -1 : 0; else if (v > 1) v = 1;
              a[n + i] = v < 0 ? v * 32768 : v * 32767;
            }
          }
          n += take;
          off += take;
          if (n === framesPerChunk) {
            const out = new Int16Array(framesPerChunk * ch);
            for (let k = 0; k < framesPerChunk; k++) {
              for (let c = 0; c < ch; c++) out[k * ch + c] = acc[c][k];
            }
            emitPcm(out, rate, ch, framesPerChunk);
            n = 0;
          }
        }
      }
    } catch {} finally { try { ad.close(); } catch {} }
  }
}

async function startAudioTap(s) {
  stopAudioTap();
  const at = s && s.getAudioTracks ? s.getAudioTracks()[0] : null;
  if (!at) return;
  if (typeof MediaStreamTrackProcessor === 'function' && typeof AudioData === 'function') {
    try {
      const proc = new MediaStreamTrackProcessor({ track: at });
      const reader = proc.readable.getReader();
      audioTapReader = reader;
      audioTapActive = true;
      pumpAudioMstp(reader).catch(err => console.warn('audio mstp:', err));
      return;
    } catch (err) {
      console.warn('audio mstp:', err);
      audioTapReader = null;
      audioTapActive = false;
    }
  }
  try {
    const ctx = new AudioContext({ latencyHint: 'interactive' });
    audioTapCtx = ctx;
    const url = URL.createObjectURL(new Blob([AUDIO_TAP_WORKLET], { type: 'application/javascript' }));
    await ctx.audioWorklet.addModule(url);
    URL.revokeObjectURL(url);
    if (audioTapCtx !== ctx) return;
    const src = ctx.createMediaStreamSource(new MediaStream([at]));
    const channels = Math.max(1, Math.min(8, src.channelCount || 2));
    const node = new AudioWorkletNode(ctx, 'pcm-tap', {
      numberOfInputs: 1,
      numberOfOutputs: 1,
      channelCount: channels,
      channelCountMode: 'explicit',
      processorOptions: { rate: ctx.sampleRate, channels },
    });
    const mute = ctx.createGain();
    mute.gain.value = 0;
    node.port.onmessage = ev => {
      const m = ev.data;
      if (!m || !m.buf) return;
      emitPcm(new Int16Array(m.buf), m.rate, m.channels, m.frames);
    };
    src.connect(node);
    node.connect(mute);
    mute.connect(ctx.destination);
    audioTapSrc = src;
    audioTapNode = node;
    audioTapGain = mute;
    audioTapNode.port.start && audioTapNode.port.start();
    if (ctx.state === 'suspended') ctx.resume().catch(() => {});
  } catch (err) {
    console.warn('audio tap:', err);
    stopAudioTap();
  }
}

function stopAudioTap() {
  audioTapActive = false;
  try { if (audioTapReader) audioTapReader.cancel().catch(() => {}); } catch {}
  audioTapReader = null;
  try { if (audioTapNode) audioTapNode.port.onmessage = null; } catch {}
  try { if (audioTapSrc) audioTapSrc.disconnect(); } catch {}
  try { if (audioTapNode) audioTapNode.disconnect(); } catch {}
  try { if (audioTapGain) audioTapGain.disconnect(); } catch {}
  try { if (audioTapCtx) audioTapCtx.close(); } catch {}
  audioTapCtx = null;
  audioTapNode = null;
  audioTapSrc = null;
  audioTapGain = null;
}

async function startShare() {
  if (sharing) return;
  if (!viewReady && captureKind === 'webview') {
    setStatus('Страница ещё не загрузилась, чуть позже', 'wait');
    return;
  }
  shareBtn.disabled = true;
  try {
    try { await ipcRenderer.invoke('set-fullscreen', true); } catch {}
    applyStageSize();
    await new Promise(r => setTimeout(r, 120));
    const s = await acquireStream(3);
    stream = s;
    refreshPending = false;
    const vt = s.getVideoTracks()[0];
    if (vt) {
      try { vt.contentHint = 'motion'; } catch {}
      // Трек захвата может завершиться при смене сайта/вкладки. Не останавливаем
      // показ, а перезахватываем фрейм и подменяем трек у гостей.
      vt.addEventListener('ended', () => { if (stream === s) scheduleRefresh('video-ended', 60); });
    }
    const at = s.getAudioTracks()[0];
    if (at) {
      try { at.contentHint = 'music'; } catch {}
      at.addEventListener('ended', () => { if (stream === s) scheduleRefresh('audio-ended', 60); });
    }
    if (!window.__QA_NO_AUDIO) await startAudioTap(s);
    blocked = false;
    sharing = true;
    publish({ type: 'invite' });
    ipcRenderer.send('sharing', true);
    shareBtn.disabled = false;
    shareBtn.textContent = 'Остановить показ';
    shareBtn.classList.add('stop');
    updateRoomUi();
    refreshShareStatus();
    showUi();
    for (const g of guests.values()) negotiate(g);
  } catch (err) {
    console.error('startShare:', err);
    shareBtn.disabled = false;
    setStatus('Не удалось начать показ: ' + (err && err.message ? err.message : err), 'err');
  }
}

function stopShare(notify) {
  const wasSharing = sharing;
  sharing = false;
  refreshPending = false;
  refreshQueued = false;
  clearTimeout(refreshTimer);
  refreshTimer = 0;
  stopAudioTap();
  const old = stream;
  stream = null;
  if (old) {
    for (const t of old.getTracks()) { try { t.stop(); } catch {} }
  }
  closeAllPeers();
  ipcRenderer.send('sharing', false);
  shareBtn.textContent = 'Начать показ';
  shareBtn.classList.remove('stop');
  updateRoomUi();
  stopUiAutoHide();
  clearInk();
  if (notify || wasSharing) publish({ type: 'stop' });
  idleStatus();
}

function kickGuest(sid) {
  const g = guests.get(sid);
  if (!g) return;
  publish({ type: 'kick', to: sid, sid });
  closePeer(g);
  guests.delete(sid);
  cursors.delete(sid);
  renderGuests();
  refreshShareStatus();
  if (!guests.size) idleStatus();
}

function kickAllGuests() {
  if (!guests.size && !sharing) return;
  for (const g of guests.values()) {
    publish({ type: 'kick', to: g.sid, sid: g.sid });
    closePeer(g);
  }
  guests.clear();
  cursors.clear();
  stopAudioTap();
  if (stream) {
    for (const t of stream.getTracks()) { try { t.stop(); } catch {} }
    stream = null;
  }
  if (sharing) {
    sharing = false;
    ipcRenderer.send('sharing', false);
    shareBtn.textContent = 'Начать показ';
    shareBtn.classList.remove('stop');
  }
  renderGuests();
  updateRoomUi();
  stopUiAutoHide();
  clearInk();
  setStatus('Гости отключены. Нажми «Начать показ», чтобы позвать снова', '');
}

// ---------------------------------------------------------------------------
// Управление гостей (общий тумблер и на каждого)

function sendControlState(g) {
  if (!g) return;
  const allowed = Boolean(g.allowControl) && captureKind === 'webview' && !blocked;
  if (sendToGuest(g, { type: 'control', allowed })) return;
  // Канал данных ещё не открыт — сообщаем состояние управления через сигналинг,
  // чтобы гость уже видел актуальный режим (и бейдж) до начала показа.
  publish({ type: 'control', to: g.sid, sid: g.sid, allowed });
}

function setGuestControl(sid, value, silent) {
  const g = guests.get(sid);
  if (!g) return;
  g.allowControl = Boolean(value);
  sendControlState(g);
  if (!silent) {
    renderGuests();
    refreshShareStatus();
  }
}

function setAllowControl(value) {
  controlToggle.checked = Boolean(value);
  for (const g of guests.values()) {
    g.allowControl = Boolean(value);
    sendControlState(g);
  }
  renderGuests();
  refreshShareStatus();
}

controlToggle.addEventListener('change', () => setAllowControl(controlToggle.checked));

// ---------------------------------------------------------------------------
// Выбор источника (окно браузера для DRM-сайтов)

async function openSourceModal() {
  showUi(false);
  modal.classList.remove('hidden');
  sourcesEl.innerHTML = '<div style="color:#8b93a3;padding:8px">Ищу окна…</div>';
  let list = [];
  try {
    list = await ipcRenderer.invoke('list-sources');
  } catch (err) {
    sourcesEl.innerHTML = '<div style="color:#f87171;padding:8px">Не удалось получить список окон</div>';
    return;
  }
  sourcesEl.innerHTML = '';

  const webviewItem = document.createElement('button');
  webviewItem.className = 'source-item';
  webviewItem.innerHTML = '<span style="font-weight:600">Сайт в общем браузере<br><span style="color:#8b93a3;font-weight:400">Управление доступно гостям</span></span>';
  webviewItem.addEventListener('click', () => chooseSource(null));
  sourcesEl.appendChild(webviewItem);

  if (!list.length) {
    const empty = document.createElement('div');
    empty.style.cssText = 'color:#8b93a3;padding:8px;grid-column:1/-1';
    empty.textContent = 'Окна не найдены';
    sourcesEl.appendChild(empty);
  }
  for (const src of list) {
    const item = document.createElement('button');
    item.className = 'source-item';
    const img = document.createElement('img');
    img.src = src.thumbnail;
    img.alt = '';
    const name = document.createElement('span');
    name.textContent = src.name;
    item.appendChild(img);
    item.appendChild(name);
    item.addEventListener('click', () => chooseSource(src.id));
    sourcesEl.appendChild(item);
  }
}

async function chooseSource(id) {
  modal.classList.add('hidden');
  const res = await ipcRenderer.invoke('select-source', { id });
  if (!res || !res.ok) {
    setStatus('Не удалось выбрать источник: ' + ((res && res.error) || 'ошибка'), 'err');
    return;
  }
  const wasSharing = sharing;
  if (wasSharing) stopShare(false);
  captureKind = res.mode === 'window' ? 'window' : 'webview';
  controlToggle.disabled = captureKind === 'window';
  updateRoomUi();
  for (const g of guests.values()) sendControlState(g);
  if (wasSharing) startShare();
}

sourceBtn.addEventListener('click', openSourceModal);
sourcesRefresh.addEventListener('click', openSourceModal);
modalClose.addEventListener('click', () => modal.classList.add('hidden'));
modal.addEventListener('click', e => { if (e.target === modal) modal.classList.add('hidden'); });

// ---------------------------------------------------------------------------
// UI-обработчики

addr.addEventListener('keydown', e => {
  if (e.key === 'Enter') {
    navigate(addr.value);
    try { webview.focus(); } catch {}
  }
});
addr.addEventListener('focus', () => addr.select());

backBtn.addEventListener('click', () => { if (webview.canGoBack()) webview.goBack(); });
fwdBtn.addEventListener('click', () => { if (webview.canGoForward()) webview.goForward(); });
reloadBtn.addEventListener('click', () => webview.reload());
shareBtn.addEventListener('click', () => (sharing ? stopShare(true) : startShare()));
kickBtn.addEventListener('click', kickAllGuests);
copyBtn.addEventListener('click', () => {
  if (!invite.textContent) return;
  ipcRenderer.send('copy', invite.textContent);
  copyBtn.textContent = 'Скопировано';
  setTimeout(() => { copyBtn.textContent = 'Копировать'; }, 1400);
});

ipcRenderer.on('download-done', (e, info) => {
  if (!info) return;
  if (info.state === 'completed') showToast('Файл сохранён: ' + info.name);
  else if (info.state === 'interrupted') showToast('Не удалось сохранить: ' + info.name);
});

// ---------------------------------------------------------------------------
// Размер сцены = видимая область окна хоста

function sendSize() {
  ipcRenderer.send('view-resized', { w: stageW, h: stageH });
}

let forcedScreen = null;
let hostFull = false;
let hostDisplay = { w: 1920, h: 1080 };

ipcRenderer.on('fs-changed', (e, info) => {
  if (!info) return;
  hostFull = Boolean(info.full);
  if (info.screen && info.screen.w >= 640 && info.screen.h >= 360) hostDisplay = info.screen;
  applyStageSize();
});

function applyStageSize() {
  let w, h;
  if (forcedScreen) {
    w = forcedScreen.w; h = forcedScreen.h;
  } else {
    const iw = Math.round(window.innerWidth) || screen.width;
    const ih = Math.round(window.innerHeight) || screen.height;
    if (hostFull || (iw >= hostDisplay.w - 2 && ih >= hostDisplay.h - 2 && ih <= hostDisplay.h)) {
      w = hostDisplay.w; h = hostDisplay.h;
    } else {
      w = iw; h = ih;
    }
  }
  w = Math.max(640, w); h = Math.max(360, h);
  if (w === stageW && h === stageH && webview.style.width) { sendSize(); return; }
  stageW = w;
  stageH = h;
  try {
    for (const t of tabs) {
      t.view.style.width = stageW + 'px';
      t.view.style.height = stageH + 'px';
    }
    inkCanvas.width = stageW;
    inkCanvas.height = stageH;
    inkCanvas.style.width = stageW + 'px';
    inkCanvas.style.height = stageH + 'px';
  } catch {}
  sendSize();
  if (inkStrokes.length || inkPings.length || inkTexts.length || cursors.size) inkDraw(performance.now());
}

let stageResizeTimer = 0;
window.addEventListener('resize', () => {
  if (forcedScreen) return;
  if (stageResizeTimer) clearTimeout(stageResizeTimer);
  stageResizeTimer = setTimeout(() => {
    stageResizeTimer = 0;
    if (Math.round(window.innerWidth) !== stageW || Math.round(window.innerHeight) !== stageH) applyStageSize();
  }, 180);
});

// Панель управления показывается при движении мыши и прячется через 4 с покоя.
let uiTimer = null;
function showUi(autoHide) {
  document.body.classList.remove('ui-hidden');
  if (uiTimer) { clearTimeout(uiTimer); uiTimer = null; }
  if (autoHide !== false) {
    uiTimer = setTimeout(() => {
      const ae = document.activeElement;
      if (ae && (ae.tagName === 'INPUT' || ae.tagName === 'TEXTAREA')) {
        showUi();
        return;
      }
      if (modal.classList.contains('hidden') && settingsModal.classList.contains('hidden')) {
        document.body.classList.add('ui-hidden');
      }
    }, 4000);
  }
}
function stopUiAutoHide() {
  if (uiTimer) { clearTimeout(uiTimer); uiTimer = null; }
  document.body.classList.remove('ui-hidden');
}

document.addEventListener('mousemove', e => {
  showUi();
  if (!sharing || !guests.size) return;
  hostCursor.x = clamp01(e.clientX / Math.max(1, window.innerWidth));
  hostCursor.y = clamp01(e.clientY / Math.max(1, window.innerHeight));
  hostCursor.at = Date.now();
  throttledSendCursors();
}, { passive: true });

document.addEventListener('keydown', e => {
  if (e.key === 'F11') {
    e.preventDefault();
    ipcRenderer.invoke('toggle-fullscreen').catch(() => {});
    return;
  }
  showUi();
});

// ---------------------------------------------------------------------------
// Настройки

function showToast(text, ms) {
  toastEl.textContent = text;
  toastEl.classList.add('visible');
  clearTimeout(showToast._t);
  showToast._t = setTimeout(() => toastEl.classList.remove('visible'), ms || 3200);
}

function showWarn(text, actionLabel, onAction) {
  warnText.textContent = text;
  warnAction.textContent = actionLabel;
  warnAction.onclick = onAction;
  warnEl.classList.add('visible');
  showWarn._action = onAction;
}
function hideWarn() {
  warnEl.classList.remove('visible');
  showWarn._action = null;
  warnCooldownUntil = Date.now() + 30000;
}
warnDismiss.addEventListener('click', hideWarn);

async function refreshExtList() {
  let list = [];
  try { list = await ipcRenderer.invoke('extensions-list'); } catch {}
  extList.textContent = '';
  if (!list.length) {
    const note = document.createElement('div');
    note.className = 'empty-note';
    note.textContent = 'Расширения не добавлены.';
    extList.appendChild(note);
    return;
  }
  for (const item of list) {
    const row = document.createElement('div');
    row.className = 'ext-item';
    const name = document.createElement('span');
    name.className = 'ext-name';
    name.textContent = item.ok ? (item.name + (item.version ? ' ' + item.version : '')) : (item.name + ': ошибка загрузки');
    name.title = item.path + (item.error ? ' — ' + item.error : '');
    row.appendChild(name);
    if (!item.ok && item.error) {
      const err = document.createElement('span');
      err.className = 'ext-err';
      err.textContent = item.error;
      row.appendChild(err);
    }
    const del = document.createElement('button');
    del.textContent = 'Убрать';
    del.addEventListener('click', async () => {
      await ipcRenderer.invoke('extension-remove', item.path);
      await refreshExtList();
      showToast('Расширение убрано');
    });
    row.appendChild(del);
    extList.appendChild(row);
  }
}

function fillSettingsUi() {
  setCodec.value = settings.codec || 'auto';
  if (setFps) setFps.value = String(settings.fpsLimit || 0);
  setBitrate.value = String(settings.maxBitrate || 0);
  setWarn.checked = settings.warnChannel !== false;
  setOverlay.checked = settings.overlay !== false;
  document.body.classList.toggle('no-stats', settings.overlay === false);
  if (updateVersion) updateVersion.textContent = appVersion;
}

async function applyHostSettings(patch) {
  const prevCodec = settings.codec;
  settings = Object.assign({}, settings, patch);
  try { settings = await ipcRenderer.invoke('settings-save', settings); } catch {}
  fillSettingsUi();
  for (const g of guests.values()) applySenderParams(g);
  if (patch && patch.fpsLimit !== undefined && stream) {
    const vt = stream.getVideoTracks()[0];
    if (vt) {
      try { vt.applyConstraints({ frameRate: { ideal: captureFps(), max: captureFps() } }).catch(() => {}); } catch {}
    }
  }
  if (patch && patch.codec && patch.codec !== prevCodec) {
    for (const g of guests.values()) {
      closePeer(g);
      if (sharing) negotiate(g);
    }
  }
}

let updateChecked = false;
let updateInfo = null;
let updateBusy = false;

function onUpdateProgress(e, p) {
  if (!p || !updateStatus) return;
  if (p.total) updateStatus.textContent = 'Загрузка ' + Math.round((p.received / p.total) * 100) + '%';
  else updateStatus.textContent = 'Загружено ' + Math.round(p.received / 1048576) + ' МБ';
}

async function checkUpdates(auto) {
  if (updateBusy) return;
  updateBusy = true;
  updateCheckBtn.disabled = true;
  if (!auto) updateStatus.textContent = 'Проверяю…';
  try {
    const res = await ipcRenderer.invoke('update-check');
    if (!res || !res.ok) {
      updateStatus.textContent = 'Не удалось проверить: ' + ((res && res.error) || 'нет связи');
      updateInstallBtn.style.display = 'none';
      return;
    }
    if (!res.hasUpdate) {
      updateInfo = null;
      updateStatus.textContent = 'Установлена последняя версия';
      updateInstallBtn.style.display = 'none';
      return;
    }
    updateInfo = res;
    updateStatus.textContent = 'Доступна версия ' + res.latest;
    updateInstallBtn.style.display = '';
    updateInstallBtn.disabled = false;
    updateInstallBtn.textContent = 'Скачать и установить';
  } catch (err) {
    updateStatus.textContent = 'Не удалось проверить обновления';
  } finally {
    updateBusy = false;
    updateCheckBtn.disabled = false;
  }
}

async function installUpdate() {
  if (!updateInfo || updateBusy) return;
  updateBusy = true;
  updateCheckBtn.disabled = true;
  updateInstallBtn.disabled = true;
  updateInstallBtn.textContent = 'Скачиваю…';
  updateStatus.textContent = 'Загрузка…';
  ipcRenderer.on('update-progress', onUpdateProgress);
  try {
    const res = await ipcRenderer.invoke('update-download', updateInfo.asset);
    if (!res || !res.ok) {
      updateStatus.textContent = 'Не удалось скачать: ' + ((res && res.error) || 'ошибка');
      updateInstallBtn.disabled = false;
      updateInstallBtn.textContent = 'Скачать и установить';
      return;
    }
    updateStatus.textContent = 'Запускаю установщик…';
    const r2 = await ipcRenderer.invoke('update-install', res.path);
    if (!r2 || !r2.ok) {
      updateStatus.textContent = 'Не удалось запустить установщик';
      updateInstallBtn.disabled = false;
      updateInstallBtn.textContent = 'Скачать и установить';
    }
  } catch (err) {
    updateStatus.textContent = 'Ошибка обновления';
  } finally {
    ipcRenderer.removeListener('update-progress', onUpdateProgress);
    updateBusy = false;
    updateCheckBtn.disabled = false;
  }
}

updateCheckBtn.addEventListener('click', () => checkUpdates(false));
updateInstallBtn.addEventListener('click', installUpdate);

ipcRenderer.on('auto-update', (e, info) => {
  if (!info) return;
  const ver = info.version || '';
  if (info.stage === 'found') {
    if (updateStatus) updateStatus.textContent = 'Найдено обновление ' + ver + ', скачиваю…';
    showToast('Найдено обновление ' + ver + ', скачиваю…', 5000);
  } else if (info.stage === 'ready') {
    if (updateStatus) updateStatus.textContent = sharing
      ? 'Обновление ' + ver + ' скачано, установится после показа'
      : 'Обновление ' + ver + ' готово';
    showToast(sharing ? 'Обновление ' + ver + ' установится после показа' : 'Обновление ' + ver + ' готово', 5000);
  } else if (info.stage === 'installing') {
    if (updateStatus) updateStatus.textContent = 'Устанавливаю обновление ' + ver + '…';
    showToast('Устанавливаю обновление ' + ver + '…', 6000);
  }
});

// ---------------------------------------------------------------------------
// VPN для сайтов: настройки и статус (ядро Xray запускает main.js)

let vpnState = { enabled: false, phase: 'off', text: 'Выключен', subUrl: '', node: 0, nodes: [] };
let vpnApplying = false;

function renderVpnState(st) {
  if (!st) return;
  vpnState = st;
  if (setVpn) setVpn.checked = Boolean(st.enabled);
  if (vpnUrl && document.activeElement !== vpnUrl) vpnUrl.value = st.subUrl || '';
  const nodes = st.nodes || [];
  if (vpnNode) {
    vpnNode.textContent = '';
    for (let i = 0; i < nodes.length; i++) {
      const o = document.createElement('option');
      o.value = String(i);
      o.textContent = nodes[i].name + (nodes[i].net ? ' · ' + nodes[i].net : '');
      vpnNode.appendChild(o);
    }
    vpnNode.disabled = !nodes.length || vpnApplying;
    vpnNode.value = String(Math.min(st.node || 0, Math.max(0, nodes.length - 1)));
  }
  if (vpnRefresh) vpnRefresh.disabled = vpnApplying || st.phase === 'loading' || st.phase === 'starting';
  if (vpnStatus) {
    vpnStatus.textContent = st.text || 'Выключен';
    vpnStatus.classList.toggle('err', st.phase === 'error');
  }
}

async function refreshVpnState() {
  try { renderVpnState(await ipcRenderer.invoke('vpn-get')); } catch {}
}

async function applyVpn(patch, reload) {
  if (vpnApplying) return;
  vpnApplying = true;
  if (vpnStatus) vpnStatus.textContent = 'Применяю…';
  if (vpnRefresh) vpnRefresh.disabled = true;
  try {
    renderVpnState(await ipcRenderer.invoke('vpn-set', patch));
  } catch {}
  vpnApplying = false;
  renderVpnState(vpnState);
  if (reload) { try { webview.reload(); } catch {} }
}

ipcRenderer.on('vpn-state', (e, st) => renderVpnState(st));
refreshVpnState();

if (setVpn) setVpn.addEventListener('change', () => {
  const want = setVpn.checked;
  const url = ((vpnUrl && vpnUrl.value) || vpnState.subUrl || '').trim();
  if (want && !url) {
    setVpn.checked = false;
    if (vpnStatus) { vpnStatus.textContent = 'Укажи ссылку подписки'; vpnStatus.classList.add('err'); }
    if (vpnUrl) vpnUrl.focus();
    return;
  }
  applyVpn({ enabled: want }, true);
});
if (vpnUrl) vpnUrl.addEventListener('change', () => {
  const url = vpnUrl.value.trim();
  if (url === (vpnState.subUrl || '')) return;
  applyVpn({ subUrl: url }, Boolean(vpnState.enabled));
});
if (vpnNode) vpnNode.addEventListener('change', () => {
  applyVpn({ node: Number(vpnNode.value) || 0 }, Boolean(vpnState.enabled && vpnState.phase === 'on'));
});
if (vpnRefresh) vpnRefresh.addEventListener('click', async () => {
  if (vpnApplying) return;
  vpnApplying = true;
  renderVpnState(vpnState);
  try { renderVpnState(await ipcRenderer.invoke('vpn-refresh')); } catch {}
  vpnApplying = false;
  renderVpnState(vpnState);
});

async function openSettings() {
  showUi(false);
  fillSettingsUi();
  refreshVpnState();
  settingsModal.classList.remove('hidden');
  if (!updateChecked) { updateChecked = true; checkUpdates(true); }
  await refreshExtList();
}
function closeSettings() {
  settingsModal.classList.add('hidden');
  showUi();
}

settingsBtn.addEventListener('click', openSettings);
settingsClose.addEventListener('click', closeSettings);
settingsModal.addEventListener('click', e => { if (e.target === settingsModal) closeSettings(); });
setCodec.addEventListener('change', () => applyHostSettings({ codec: setCodec.value }));
setFps.addEventListener('change', () => applyHostSettings({ fpsLimit: Number(setFps.value) || 0 }));
setBitrate.addEventListener('change', () => applyHostSettings({ maxBitrate: Number(setBitrate.value) || 0 }));
setWarn.addEventListener('change', () => applyHostSettings({ warnChannel: setWarn.checked }));
setOverlay.addEventListener('change', () => applyHostSettings({ overlay: setOverlay.checked }));
extAdd.addEventListener('click', async () => {
  const res = await ipcRenderer.invoke('extension-add');
  if (!res || res.canceled) return;
  await refreshExtList();
  showToast('Расширение добавлено. Перезагружаю страницу.');
  try { webview.reload(); } catch {}
});

// ---------------------------------------------------------------------------
// Рисунки, текст, метки и курсоры гостей поверх страницы (0..1)

const inkCanvas = $('ink');
const inkCtx = inkCanvas.getContext('2d');
const cursorsCanvas = $('cursors');
const cursorsCtx = cursorsCanvas.getContext('2d');
const PING_MS = 1600;
const INK_FADE_MS = PING_MS;
const INK_STROKE_MS = 5000;
const INK_STROKE_FADE_MS = 700;
const INK_TEXT_MS = 8000;
const INK_TEXT_FADE_MS = 700;
let inkStrokes = [];
let inkPings = [];
let inkTexts = [];
let inkRaf = 0;
let inkIdSeq = 0;
const cursors = new Map();
const hostCursor = { x: -1, y: -1, at: 0 };
let cursorSendTimer = 0;

function clamp01(v) {
  const n = Number(v);
  if (!Number.isFinite(n)) return 0;
  return n < 0 ? 0 : n > 1 ? 1 : n;
}

function inkColor(raw) {
  return typeof raw === 'string' && /^#[0-9a-f]{6}$/i.test(raw) ? raw : '#ffd23f';
}

function inkWidth(raw) {
  const n = Number(raw);
  if (!Number.isFinite(n) || n <= 0) return 0.006;
  return Math.max(0.0015, Math.min(0.04, n));
}

function newInkId() {
  return 'i-' + Date.now().toString(36) + '-' + (++inkIdSeq);
}

const inkExpireTimers = new Set();
function inkFrame(now) {
  inkRaf = 0;
  inkDraw(now);
}
function scheduleInk() {
  if (!inkRaf) inkRaf = requestAnimationFrame(inkFrame);
}
// Страховка на случай, когда rAF в свёрнутом/перекрытом окне не тикает:
// по истечении TTL перерисовываем и чистим аннотации по таймеру.
function inkExpireIn(ms) {
  const t = setTimeout(() => {
    inkExpireTimers.delete(t);
    inkDraw(performance.now());
  }, ms);
  inkExpireTimers.add(t);
  if (inkExpireTimers.size > 60) {
    const first = inkExpireTimers.values().next().value;
    clearTimeout(first);
    inkExpireTimers.delete(first);
  }
}

function relayInk(sourceGuest, op) {
  const msg = { type: 'ink', op };
  for (const g of guests.values()) {
    if (sourceGuest && g === sourceGuest) continue;
    sendToGuest(g, msg);
  }
}

function handleInk(m, guest) {
  if (!m || typeof m !== 'object') return;
  const now = performance.now();
  const sid = guest ? guest.sid : '';
  const author = guest ? guest.name : 'Гость';
  const authorColor = guest ? guest.color : '#ffd23f';
  const op = Object.assign({}, m, { sid, name: author, authorColor, id: m.id || newInkId() });
  if (m.k === 'down') {
    const stroke = {
      id: op.id, c: inkColor(m.c), w: inkWidth(m.w),
      pts: [[clamp01(m.x), clamp01(m.y)]], t0: now, author, authorColor, sid,
    };
    inkStrokes.push(stroke);
    if (inkStrokes.length > 300) inkStrokes.shift();
    inkExpireIn(INK_STROKE_MS + INK_STROKE_FADE_MS + 100);
    relayInk(guest, op);
  } else if (m.k === 'move') {
    const s = inkStrokes.find(x => x.id === op.id) || [...inkStrokes].reverse().find(x => x.sid === sid);
    if (!s || !Array.isArray(m.pts)) return;
    s.t0 = now;
    for (const p of m.pts) {
      if (!Array.isArray(p) || p.length < 2) continue;
      s.pts.push([clamp01(p[0]), clamp01(p[1])]);
      if (s.pts.length >= 6000) break;
    }
    relayInk(guest, op);
  } else if (m.k === 'up') {
    const s = inkStrokes.find(x => x.id === op.id) || [...inkStrokes].reverse().find(x => x.sid === sid);
    if (s) s.t0 = now;
    inkExpireIn(INK_STROKE_MS + INK_STROKE_FADE_MS + 100);
    relayInk(guest, op);
  } else if (m.k === 'ping') {
    inkPings.push({
      id: op.id, x: clamp01(m.x), y: clamp01(m.y), t0: now,
      c: inkColor(m.c), author, authorColor, sid,
    });
    inkExpireIn(PING_MS + 150);
    relayInk(guest, op);
  } else if (m.k === 'text') {
    const text = String(m.text || '').trim().slice(0, 240);
    if (!text) return;
    inkTexts.push({
      id: op.id, x: clamp01(m.x), y: clamp01(m.y), text, t0: now,
      c: inkColor(m.c), size: Math.max(0.02, Math.min(0.08, Number(m.size) || 0.034)),
      author, authorColor, sid,
    });
    if (inkTexts.length > 50) inkTexts.shift();
    inkExpireIn(INK_TEXT_MS + INK_TEXT_FADE_MS + 100);
    relayInk(guest, op);
  } else if (m.k === 'undo') {
    undoInk(op.id, sid || null);
    relayInk(guest, op);
  } else if (m.k === 'clear') {
    clearInk();
    relayInk(guest, op);
    return;
  }
  scheduleInk();
}

function undoInk(id, sid) {
  const arrays = [inkStrokes, inkPings, inkTexts];
  if (id) {
    for (const arr of arrays) {
      const i = arr.findIndex(x => x.id === id);
      if (i >= 0) { arr.splice(i, 1); return; }
    }
  }
  // Если id не пришёл — убираем последнюю аннотацию этого гостя (или общую).
  let bestArr = null, bestIdx = -1, bestT = -1;
  for (const arr of arrays) {
    for (let i = arr.length - 1; i >= 0; i--) {
      if (sid && arr[i].sid !== sid) continue;
      if (arr[i].t0 > bestT) { bestT = arr[i].t0; bestArr = arr; bestIdx = i; }
    }
  }
  if (bestArr && bestIdx >= 0) bestArr.splice(bestIdx, 1);
}

function clearInk() {
  inkStrokes = [];
  inkPings = [];
  inkTexts = [];
  cursors.clear();
  if (inkRaf) { cancelAnimationFrame(inkRaf); inkRaf = 0; }
  for (const t of inkExpireTimers) clearTimeout(t);
  inkExpireTimers.clear();
  inkCtx.clearRect(0, 0, stageW, stageH);
  cursorsCtx.clearRect(0, 0, stageW, stageH);
}

function drawAuthorLabel(text, color, x, y, maxSize, ctx) {
  if (!text) return;
  const c = ctx || inkCtx;
  const size = Math.max(11, Math.round(stageH * 0.013));
  c.save();
  c.font = '600 ' + size + 'px "Segoe UI", system-ui, sans-serif';
  const w = c.measureText(text).width;
  const bx = Math.max(2, Math.min(stageW - w - 14, x));
  const by = Math.max(2, y - size - 8);
  c.fillStyle = 'rgba(11,12,14,.78)';
  c.beginPath();
  c.roundRect ? c.roundRect(bx, by, w + 12, size + 6, 4) : c.rect(bx, by, w + 12, size + 6);
  c.fill();
  c.fillStyle = color || '#ffd23f';
  c.textBaseline = 'top';
  c.fillText(text, bx + 6, by + 3);
  c.restore();
}

function wrapCanvasText(text, maxW) {
  const words = text.split(/\s+/);
  const lines = [];
  let line = '';
  for (const w of words) {
    const test = line ? line + ' ' + w : w;
    if (inkCtx.measureText(test).width > maxW && line) {
      lines.push(line);
      line = w;
    } else {
      line = test;
    }
  }
  if (line) lines.push(line);
  return lines.slice(0, 8);
}

function inkDraw(now) {
  now = now || performance.now();
  inkCtx.clearRect(0, 0, stageW, stageH);
  inkCtx.lineCap = 'round';
  inkCtx.lineJoin = 'round';

  inkStrokes = inkStrokes.filter(s => now - s.t0 < INK_STROKE_MS);
  for (const s of inkStrokes) {
    const pts = s.pts;
    if (!pts.length) continue;
    const left = INK_STROKE_MS - (now - s.t0);
    const alpha = left >= INK_STROKE_FADE_MS ? 1 : Math.max(0, left / INK_STROKE_FADE_MS);
    if (alpha <= 0) continue;
    const lw = Math.max(2, s.w * stageH);
    const x0 = pts[0][0] * stageW;
    const y0 = pts[0][1] * stageH;
    inkCtx.save();
    inkCtx.globalAlpha = alpha;
    if (pts.length === 1) {
      inkCtx.beginPath();
      inkCtx.arc(x0, y0, lw / 2, 0, Math.PI * 2);
      inkCtx.fillStyle = s.c;
      inkCtx.fill();
      inkCtx.lineWidth = 2;
      inkCtx.strokeStyle = 'rgba(11,12,14,.8)';
      inkCtx.stroke();
    } else {
      inkCtx.beginPath();
      inkCtx.moveTo(x0, y0);
      for (let i = 1; i < pts.length; i++) inkCtx.lineTo(pts[i][0] * stageW, pts[i][1] * stageH);
      inkCtx.strokeStyle = 'rgba(11,12,14,.8)';
      inkCtx.lineWidth = lw + 3;
      inkCtx.stroke();
      inkCtx.strokeStyle = s.c;
      inkCtx.lineWidth = lw;
      inkCtx.stroke();
      drawAuthorLabel(s.author, s.authorColor, x0 + 8, y0 + 2);
    }
    inkCtx.restore();
  }

  inkTexts = inkTexts.filter(t => now - t.t0 < INK_TEXT_MS);
  for (const t of inkTexts) {
    const left = INK_TEXT_MS - (now - t.t0);
    const alpha = left >= INK_TEXT_FADE_MS ? 1 : Math.max(0, left / INK_TEXT_FADE_MS);
    if (alpha <= 0) continue;
    const px = t.size * stageH;
    const x = t.x * stageW;
    const y = t.y * stageH;
    inkCtx.save();
    inkCtx.globalAlpha = alpha;
    inkCtx.font = '600 ' + Math.round(px) + 'px "Segoe UI", system-ui, sans-serif';
    const lines = wrapCanvasText(t.text, stageW * 0.55);
    const lineH = Math.round(px * 1.25);
    let maxW = 0;
    for (const line of lines) maxW = Math.max(maxW, inkCtx.measureText(line).width);
    const pad = Math.round(px * 0.32);
    const bx = Math.max(6, Math.min(stageW - maxW - pad * 2 - 6, x));
    const by = Math.max(6, Math.min(stageH - lineH * lines.length - pad * 2 - 22, y));
    inkCtx.fillStyle = 'rgba(11,12,14,.86)';
    inkCtx.beginPath();
    if (inkCtx.roundRect) inkCtx.roundRect(bx, by, maxW + pad * 2, lineH * lines.length + pad * 2, 8);
    else inkCtx.rect(bx, by, maxW + pad * 2, lineH * lines.length + pad * 2);
    inkCtx.fill();
    inkCtx.strokeStyle = t.c || '#ffd23f';
    inkCtx.lineWidth = 2;
    inkCtx.stroke();
    inkCtx.fillStyle = '#f4f6fa';
    inkCtx.textBaseline = 'top';
    lines.forEach((line, i) => inkCtx.fillText(line, bx + pad, by + pad + i * lineH));
    inkCtx.restore();
    drawAuthorLabel(t.author, t.authorColor, bx, by);
  }

  inkPings = inkPings.filter(p => now - p.t0 < PING_MS);
  for (const p of inkPings) {
    const k = Math.min(1, (now - p.t0) / PING_MS);
    const x = p.x * stageW;
    const y = p.y * stageH;
    const r = stageH * 0.032 * (1 + 0.85 * k);
    const alpha = k < 0.62 ? 1 : Math.max(0, 1 - (k - 0.62) / 0.38);
    inkCtx.save();
    inkCtx.globalAlpha = alpha;
    inkCtx.beginPath();
    inkCtx.arc(x, y, r, 0, Math.PI * 2);
    inkCtx.lineWidth = 7;
    inkCtx.strokeStyle = 'rgba(11,12,14,.75)';
    inkCtx.stroke();
    inkCtx.lineWidth = 4;
    inkCtx.strokeStyle = p.c || '#ffd23f';
    inkCtx.stroke();
    inkCtx.beginPath();
    inkCtx.arc(x, y, Math.max(5, stageH * 0.008), 0, Math.PI * 2);
    inkCtx.fillStyle = p.c || '#ffd23f';
    inkCtx.fill();
    inkCtx.lineWidth = 2;
    inkCtx.strokeStyle = 'rgba(11,12,14,.85)';
    inkCtx.stroke();
    inkCtx.restore();
    drawAuthorLabel(p.author, p.authorColor, x + r * 0.7, y - r * 0.35);
  }

  drawCursors();

  if (inkPings.length || inkStrokes.length || inkTexts.length || cursors.size) {
    if (!inkRaf) inkRaf = requestAnimationFrame(inkFrame);
  } else {
    inkRaf = 0;
  }
}

function drawCursors() {
  cursorsCtx.clearRect(0, 0, stageW, stageH);
  const curNow = Date.now();
  const curSize = Math.max(12, Math.round(stageH * 0.017));
  for (const [sid, c] of cursors) {
    if (curNow - c.at > 2500) { cursors.delete(sid); continue; }
    const x = c.x * stageW;
    const y = c.y * stageH;
    cursorsCtx.save();
    cursorsCtx.fillStyle = c.color;
    cursorsCtx.strokeStyle = 'rgba(11,12,14,.85)';
    cursorsCtx.lineWidth = 2;
    cursorsCtx.beginPath();
    cursorsCtx.moveTo(x, y);
    cursorsCtx.lineTo(x + curSize * 0.55, y + curSize * 1.5);
    cursorsCtx.lineTo(x + curSize * 0.9, y + curSize * 0.95);
    cursorsCtx.lineTo(x + curSize * 1.55, y + curSize * 0.72);
    cursorsCtx.closePath();
    cursorsCtx.fill();
    cursorsCtx.stroke();
    drawAuthorLabel(c.name, c.color, x + curSize * 1.2, y + curSize * 1.5, 0, cursorsCtx);
    cursorsCtx.restore();
  }
}

function handleGuestCursor(g, m) {
  if (!g) return;
  cursors.set(g.sid, {
    x: clamp01(m.x), y: clamp01(m.y),
    name: g.name, color: g.color, at: Date.now(),
  });
  throttledSendCursors();
  scheduleInk();
}

function cursorList() {
  const list = [];
  if (hostCursor.at && Date.now() - hostCursor.at < 2500) {
    list.push({ sid: 'host', name: 'Хост', color: '#9aa3b2', x: hostCursor.x, y: hostCursor.y });
  }
  for (const g of guests.values()) {
    const c = cursors.get(g.sid);
    if (c && Date.now() - c.at < 2500) {
      list.push({ sid: g.sid, name: g.name, color: g.color, x: c.x, y: c.y });
    }
  }
  return list;
}

function sendCursors(g) {
  const list = cursorList();
  if (!list.length) return;
  const msg = { type: 'cursors', list };
  if (g) sendToGuest(g, msg);
  else broadcastGuests(msg);
}

function throttledSendCursors() {
  if (cursorSendTimer) return;
  cursorSendTimer = setTimeout(() => {
    cursorSendTimer = 0;
    sendCursors();
  }, 50);
}

// ---------------------------------------------------------------------------
// Статистика, предупреждение о канале, фоновые проверки

let statsBusy = false;
let warnCooldownUntil = 0;

async function collectHostStats() {
  if (statsBusy) return;
  statsBusy = true;
  try {
    if (!sharing) {
      statsEl.textContent = 'Показ не идёт';
      return;
    }
    const lines = [];
    let live = 0;
    let minAvail = Infinity;
    let warnMsg = '';
    for (const g of guests.values()) {
      if (!g.pc || g.pc.connectionState !== 'connected') continue;
      live++;
      let stats;
      try { stats = await g.pc.getStats(); } catch { continue; }
      let out = null, remote = null, pair = null;
      stats.forEach(r => {
        if (r.type === 'outbound-rtp' && r.kind === 'video') out = r;
        if (r.type === 'remote-inbound-rtp' && r.kind === 'video') remote = r;
        if (r.type === 'candidate-pair' && r.state === 'succeeded' && (!pair || r.nominated)) pair = r;
      });
      const now = performance.now();
      const bytes = out ? (out.bytesSent || 0) : 0;
      let mbps = 0;
      if (g.prevBytes !== undefined && g.prevTs) {
        mbps = Math.max(0, (bytes - g.prevBytes) * 8 / ((now - g.prevTs) / 1000) / 1e6);
      }
      g.prevBytes = bytes;
      g.prevTs = now;
      const fps = out && out.framesPerSecond ? out.framesPerSecond : 0;
      const avail = pair && pair.availableOutgoingBitrate ? pair.availableOutgoingBitrate : 0;
      g.lastAvail = avail;
      const loss = remote && Number.isFinite(remote.fractionLost) ? remote.fractionLost : 0;
      const rtt = pair && Number.isFinite(pair.currentRoundTripTime) ? pair.currentRoundTripTime * 1000 : 0;
      lines.push(g.name + ': ' + fps.toFixed(0) + ' fps, ' + mbps.toFixed(1) + ' Мбит/с'
        + (avail ? ', канал ' + (avail / 1e6).toFixed(1) + ' Мбит/с' : '')
        + (loss > 0.005 ? ', потери ' + (loss * 100).toFixed(1) + '%' : '')
        + (rtt ? ', RTT ' + rtt.toFixed(0) + ' мс' : ''));
      if (settings.warnChannel && Date.now() > warnCooldownUntil) {
        if (avail > 0 && mbps > avail * 0.88 && mbps > 1.5) {
          minAvail = Math.min(minAvail, avail);
          warnMsg = 'Канал не тянет: доступно ' + (avail / 1e6).toFixed(1) + ' Мбит/с, поток ' + mbps.toFixed(1) + ' Мбит/с. Снизить битрейт всем?';
        } else if (loss > 0.05) {
          minAvail = Math.min(minAvail, avail || 8000000);
          warnMsg = 'Потери ' + (loss * 100).toFixed(1) + '% у гостя «' + g.name + '». Снизить битрейт всем?';
        }
      }
    }
    statsEl.textContent = 'Гостей: ' + guests.size + ', смотрят: ' + live + '\n'
      + (lines.length ? lines.join('\n') : 'Поток ещё не идёт');
    if (warnMsg) {
      const target = Math.max(1500000, Math.round((Number.isFinite(minAvail) ? minAvail : 8000000) * 0.7));
      showWarn(warnMsg, 'Снизить битрейт', () => {
        for (const g of guests.values()) setGuestCap(g, target);
        hideWarn();
        showToast('Потолок битрейта снижен до ' + Math.round(target / 1e6) + ' Мбит/с');
      });
    }
  } finally {
    statsBusy = false;
  }
}

setInterval(() => {
  const now = Date.now();
  for (const [sid, g] of [...guests]) {
    const alive = g.pc && g.pc.connectionState === 'connected';
    if (now - g.lastHelloAt > 7000 && !alive) {
      closePeer(g);
      guests.delete(sid);
      cursors.delete(sid);
      renderGuests();
      refreshShareStatus();
      idleStatus();
      continue;
    }
    if (!sharing || blocked) continue;
    if (!g.pc) negotiate(g);
    else {
      const st = g.pc.connectionState;
      if ((st === 'new' || st === 'connecting') && now - g.createdAt > 12000) {
        closePeer(g);
        negotiate(g);
      }
    }
  }
  collectHostStats();
}, 1000);

// ---------------------------------------------------------------------------
// Запуск

init();

async function init() {
  const state = await ipcRenderer.invoke('get-state');
  token = state.token;
  invite.textContent = token.slice(0, 4) + '-' + token.slice(4);
  hostHz = state.hz || 100;
  appVersion = state.version || '1.0.0';
  settings = Object.assign({ overlay: true, codec: 'auto', maxBitrate: 0, warnChannel: true }, state.settings || {});
  if (state.screen && state.screen.w && state.screen.h) forcedScreen = state.screen;
  if (state.display && state.display.w >= 640) hostDisplay = state.display;
  fillSettingsUi();
  setupTabs();
  applyStageSize();

  ipcRenderer.send('allow-control', true);
  initSignal();

  try {
    const vpn = await ipcRenderer.invoke('detect-vpn');
    vpnSuspected = Boolean(vpn && vpn.suspected);
    if (vpnSuspected) {
      setTimeout(() => showToast('Найден VPN (' + vpn.hits.join(', ') + '), он может мешать гостям подключиться', 7000), 800);
    }
  } catch {}

  if (state.autostart) {
    const timer = setInterval(() => {
      if (viewReady) {
        clearInterval(timer);
        setTimeout(() => startShare(), 600);
      }
    }, 300);
    setTimeout(() => clearInterval(timer), 60000);
  }
}

// Отладочный доступ для автотестов (не отображается в UI)
window.__sb = {
  get pc() { const g = guests.values().next().value; return g ? g.pc : null; },
  get audioPc() { return null; },
  get dc() { const g = guests.values().next().value; return g ? g.dc : null; },
  get stream() { return stream; },
  get sharing() { return sharing; },
  get captureKind() { return captureKind; },
  get allowControl() { return controlToggle.checked; },
  get guestPresent() { return guests.size > 0; },
  get signalOnline() { return signalOnline; },
  get blocked() { return blocked; },
  get guests() { return [...guests.values()]; },
  get settings() { return settings; },
  get wsOnline() { return wsOnline; },
  get tabs() { return tabs.map(t => ({ id: t.id, title: t.title, url: t.url, active: t === activeTab })); },
  get statsText() { return statsEl.textContent; },
  get warnVisible() { return warnEl.classList.contains('visible'); },
  startShare,
  stopShare: () => stopShare(true),
  kick: kickAllGuests,
  kickGuest,
  navigate,
  setControl: setAllowControl,
  setGuestControl,
  chooseSource,
  addTab,
  switchTab,
  closeTab,
  openSettings,
  get inkStrokes() { return inkStrokes; },
  get inkRaf() { return inkRaf; },
  get inkPings() { return inkPings; },
  get inkTexts() { return inkTexts; },
  get cursors() { return [...cursors.values()]; },
  clearInk,
};
