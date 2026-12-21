'use strict';

// Минимальный MQTT 3.1.1 over WebSocket: CONNECT, SUBSCRIBE (QoS 0), PUBLISH (QoS 0), PINGREQ.
// Нужен только для обмена сигналингом WebRTC через публичный брокер.

(function (global) {
  var textEncoder = new TextEncoder();
  var textDecoder = new TextDecoder();

  function encLen(n) {
    var out = [];
    do {
      var b = n % 128;
      n = Math.floor(n / 128);
      if (n > 0) b |= 128;
      out.push(b);
    } while (n > 0);
    return out;
  }

  function strBytes(s) {
    var b = textEncoder.encode(s);
    var out = new Uint8Array(2 + b.length);
    out[0] = (b.length >> 8) & 255;
    out[1] = b.length & 255;
    out.set(b, 2);
    return out;
  }

  function concat(parts) {
    var total = 0;
    for (var i = 0; i < parts.length; i++) total += parts[i].length;
    var out = new Uint8Array(total);
    var off = 0;
    for (var j = 0; j < parts.length; j++) {
      out.set(parts[j], off);
      off += parts[j].length;
    }
    return out;
  }

  function packet(firstByte, body) {
    var len = encLen(body.length);
    var out = new Uint8Array(1 + len.length + body.length);
    out[0] = firstByte;
    out.set(len, 1);
    out.set(body, 1 + len.length);
    return out;
  }

  function buildConnect(clientId, keepAlive) {
    var body = concat([
      strBytes('MQTT'),
      new Uint8Array([4, 0x02, (keepAlive >> 8) & 255, keepAlive & 255]),
      strBytes(clientId),
    ]);
    return packet(0x10, body);
  }

  function buildSubscribe(packetId, topic) {
    var body = concat([
      new Uint8Array([(packetId >> 8) & 255, packetId & 255]),
      strBytes(topic),
      new Uint8Array([0]),
    ]);
    return packet(0x82, body);
  }

  function buildPublish(topic, payloadStr) {
    var body = concat([strBytes(topic), textEncoder.encode(payloadStr)]);
    return packet(0x30, body);
  }

  function MqttLite(opts) {
    this.brokers = (opts && opts.brokers) || [];
    this.clientId = (opts && opts.clientId) || 'sb-' + Math.random().toString(16).slice(2);
    this.onMessage = (opts && opts.onMessage) || function () {};
    this.onStatus = (opts && opts.onStatus) || function () {};
    this.ws = null;
    this.buf = new Uint8Array(0);
    this.brokerIdx = 0;
    this.packetId = 1;
    this.topics = [];
    this.connected = false;
    this.stopped = false;
    this.pingTimer = null;
    this.retryTimer = null;
    this.connackTimer = null;
  }

  MqttLite.prototype.start = function () {
    this.stopped = false;
    this._connect();
  };

  MqttLite.prototype.stop = function () {
    this.stopped = true;
    this._cleanup();
    if (this.ws) {
      try { this.ws.close(); } catch (e) {}
      this.ws = null;
    }
    this.connected = false;
  };

  MqttLite.prototype.subscribe = function (topic) {
    if (this.topics.indexOf(topic) === -1) this.topics.push(topic);
    if (this.connected) this._sendSubscribe(topic);
  };

  MqttLite.prototype.publish = function (topic, obj) {
    if (!this.connected || !this.ws) return false;
    try {
      this.ws.send(buildPublish(topic, JSON.stringify(obj)));
      return true;
    } catch (e) {
      return false;
    }
  };

  MqttLite.prototype._sendSubscribe = function (topic) {
    var id = this.packetId++;
    if (this.packetId > 65000) this.packetId = 1;
    try {
      this.ws.send(buildSubscribe(id, topic));
    } catch (e) {}
  };

  MqttLite.prototype._cleanup = function () {
    clearInterval(this.pingTimer);
    clearTimeout(this.retryTimer);
    clearTimeout(this.connackTimer);
    this.pingTimer = null;
    this.retryTimer = null;
    this.connackTimer = null;
  };

  MqttLite.prototype._connect = function () {
    if (this.stopped) return;
    var self = this;
    var url = this.brokers[this.brokerIdx % this.brokers.length];
    this._cleanup();
    this.buf = new Uint8Array(0);
    this.connected = false;

    var ws;
    try {
      ws = new WebSocket(url, 'mqtt');
    } catch (e) {
      this._next(1500);
      return;
    }
    ws.binaryType = 'arraybuffer';
    this.ws = ws;

    var opened = false;
    var settled = false;

    this.connackTimer = setTimeout(function () {
      if (settled) return;
      settled = true;
      try { ws.close(); } catch (e) {}
      self._next(1200);
    }, 7000);

    ws.onopen = function () {
      if (self.ws !== ws) return;
      opened = true;
      self.onStatus('connecting', url);
      try {
        ws.send(buildConnect(self.clientId, 45));
      } catch (e) {}
    };

    ws.onmessage = function (ev) {
      if (self.ws !== ws) return;
      var data = ev.data;
      if (!(data instanceof ArrayBuffer)) return;
      self._append(new Uint8Array(data));
      self._parse(function (type, body) {
        if (type === 0x20) {
          if (body[1] !== 0) return; // CONNACK refused
          if (settled) return;
          settled = true;
          clearTimeout(self.connackTimer);
          self.connected = true;
          for (var i = 0; i < self.topics.length; i++) self._sendSubscribe(self.topics[i]);
          clearInterval(self.pingTimer);
          self.pingTimer = setInterval(function () {
            if (self.connected && self.ws) {
              try { self.ws.send(new Uint8Array([0xC0, 0x00])); } catch (e) {}
            }
          }, 15000);
          self.onStatus('online', url);
        } else if (type === 0x30) {
          var tl = (body[0] << 8) | body[1];
          if (body.length < 2 + tl) return;
          var topic = textDecoder.decode(body.subarray(2, 2 + tl));
          var text = textDecoder.decode(body.subarray(2 + tl));
          try {
            self.onMessage(topic, text);
          } catch (e) {}
        }
      });
    };

    ws.onerror = function () {
      // onclose придёт следом
    };

    ws.onclose = function () {
      if (self.ws !== ws) return;
      self._cleanup();
      self.connected = false;
      self.ws = null;
      self.onStatus('offline', url);
      if (!self.stopped) {
        if (opened) {
          self._next(1200);
        } else {
          self.brokerIdx++;
          self._next(300);
        }
      }
    };
  };

  MqttLite.prototype._next = function (delay) {
    if (this.stopped) return;
    clearTimeout(this.retryTimer);
    var self = this;
    this.retryTimer = setTimeout(function () { self._connect(); }, delay);
  };

  MqttLite.prototype._append = function (chunk) {
    var out = new Uint8Array(this.buf.length + chunk.length);
    out.set(this.buf, 0);
    out.set(chunk, this.buf.length);
    this.buf = out;
  };

  MqttLite.prototype._parse = function (onPacket) {
    var buf = this.buf;
    var offset = 0;
    while (true) {
      if (buf.length - offset < 2) break;
      var mult = 1;
      var rem = 0;
      var i = offset + 1;
      var complete = false;
      var count = 0;
      while (i < buf.length && count < 4) {
        var b = buf[i++];
        count++;
        rem += (b & 127) * mult;
        if ((b & 128) === 0) {
          complete = true;
          break;
        }
        mult *= 128;
      }
      if (!complete) break;
      var headerLen = i - offset;
      if (buf.length - offset < headerLen + rem) break;
      var first = buf[offset];
      var body = buf.subarray(offset + headerLen, offset + headerLen + rem);
      offset += headerLen + rem;
      try {
        onPacket(first & 0xF0, body);
      } catch (e) {}
    }
    if (offset > 0) this.buf = buf.slice(offset);
  };

  global.MqttLite = MqttLite;
})(typeof window !== 'undefined' ? window : this);
