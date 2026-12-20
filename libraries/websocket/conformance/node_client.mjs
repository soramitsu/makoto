// Node's built-in WebSocket client (undici) against the Makoto server, loopback only.
//
// usage: node node_client.mjs PORT
//
// Runs the scenarios below one connection after another and prints one JSON line per
// scenario: {name, ok, detail}. node_interop.py starts the server and checks both
// sides. No third-party modules.

const port = Number(process.argv[2]);
const url = `ws://127.0.0.1:${port}/kyc/status/ws`;

function seeded(seed) {
  let x = seed >>> 0 || 1;
  return () => {
    x ^= x << 13; x >>>= 0;
    x ^= x >>> 17;
    x ^= x << 5; x >>>= 0;
    return x / 4294967296;
  };
}

function randomText(rnd, n) {
  const pool = ['a', 'z', ' ', 'é', 'κ', '€', '✓', '🐋', '𐍈', '\u0000', '\uffff'];
  let s = '';
  while (s.length < n) s += pool[Math.floor(rnd() * pool.length)];
  return s;
}

function equalBytes(a, b) {
  const x = new Uint8Array(a), y = new Uint8Array(b);
  if (x.length !== y.length) return false;
  for (let i = 0; i < x.length; i++) if (x[i] !== y[i]) return false;
  return true;
}

// Open, send each message after the previous echo arrives, then close with
// `close` ([code, reason] or [] for no status). Resolves with what was seen.
function session(messages, close, binary) {
  return new Promise((resolve) => {
    const ws = new WebSocket(url);
    ws.binaryType = 'arraybuffer';
    const got = [];
    let i = 0;
    const timer = setTimeout(() => { try { ws.close(); } catch (e) {} resolve({ error: 'timeout', got }); }, 20000);
    ws.onopen = () => {
      if (messages.length === 0) ws.close(...close);
      else ws.send(messages[0]);
    };
    ws.onmessage = (ev) => {
      got.push(ev.data);
      i += 1;
      if (i < messages.length) ws.send(messages[i]);
      else ws.close(...close);
    };
    ws.onerror = () => {};
    ws.onclose = (ev) => {
      clearTimeout(timer);
      resolve({ code: ev.code, reason: ev.reason, clean: ev.wasClean, got, protocol: ws.protocol, extensions: ws.extensions });
    };
  });
}

function sameMessages(sent, got) {
  if (sent.length !== got.length) return false;
  for (let i = 0; i < sent.length; i++) {
    const a = sent[i], b = got[i];
    if (typeof a === 'string') { if (a !== b) return false; }
    else if (!(b instanceof ArrayBuffer) || !equalBytes(a, b)) return false;
  }
  return true;
}

const scenarios = [];
const add = (name, run) => scenarios.push({ name, run });

add('text-echo', async () => {
  const rnd = seeded(11);
  const msgs = ['', 'hello', 'κόσμε 🐋', 'x'.repeat(125), 'x'.repeat(126), 'y'.repeat(65535)];
  for (let k = 0; k < 20; k++) msgs.push(randomText(rnd, Math.floor(rnd() * 2000)));
  const r = await session(msgs, [1000, 'done']);
  const ok = sameMessages(msgs, r.got) && r.code === 1000 && r.reason === 'done' && r.clean
    && r.extensions === '' && r.protocol === '';
  return { ok, detail: { code: r.code, reason: r.reason, clean: r.clean, n: r.got.length, ext: r.extensions } };
});

add('binary-echo', async () => {
  const rnd = seeded(12);
  const msgs = [0, 1, 125, 126, 127, 65535, 65536].map((n) => {
    const b = new Uint8Array(n);
    for (let j = 0; j < n; j++) b[j] = Math.floor(rnd() * 256);
    return b.buffer;
  });
  const r = await session(msgs, [4001, 'bye ✓']);
  const ok = sameMessages(msgs, r.got) && r.code === 4001 && r.reason === 'bye ✓' && r.clean;
  return { ok, detail: { code: r.code, reason: r.reason, clean: r.clean, n: r.got.length } };
});

add('many-messages', async () => {
  const rnd = seeded(13);
  const msgs = [];
  for (let k = 0; k < 300; k++) {
    if (rnd() < 0.5) msgs.push(randomText(rnd, Math.floor(rnd() * 8000)));
    else {
      const n = Math.floor(rnd() * 20000);
      const b = new Uint8Array(n);
      for (let j = 0; j < n; j++) b[j] = Math.floor(rnd() * 256);
      msgs.push(b.buffer);
    }
  }
  const r = await session(msgs, [1000, '']);
  const ok = sameMessages(msgs, r.got) && r.code === 1000 && r.clean;
  return { ok, detail: { code: r.code, n: r.got.length } };
});

add('close-without-status', async () => {
  const r = await session(['ping?'], []);
  const ok = r.got.length === 1 && r.got[0] === 'ping?' && r.code === 1005 && r.clean;
  return { ok, detail: { code: r.code, reason: r.reason, clean: r.clean } };
});

add('frame-over-limit', async () => {
  const big = new Uint8Array(65537).buffer;
  const r = await session([big], [1000, 'unreached']);
  const ok = r.got.length === 0 && r.code === 1009;
  return { ok, detail: { code: r.code, reason: r.reason, clean: r.clean } };
});

const only = process.argv[3];
for (const s of scenarios) {
  if (only && s.name !== only) continue;
  let out;
  try { out = await s.run(); } catch (e) { out = { ok: false, detail: String(e) }; }
  console.log(JSON.stringify({ name: s.name, ok: out.ok, detail: out.detail }));
}
