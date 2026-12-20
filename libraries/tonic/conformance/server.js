// gRPC test server for the tonic conformance run, on loopback only. Node's own `http2`
// module; gRPC messages are framed by hand (no grpc package is installed or needed).
//
//   node server.js DIR HOST
//
// DIR holds the throwaway test PKI made by make_certs.sh. Listens on 127.0.0.1 with
// ephemeral ports and prints one line
//   PORTS main=P alpn=P stall=P
// main:  HTTP/2 over TLS 1.3, ALPN h2, client certificates required (signed by ca.pem).
// alpn:  TLS 1.3 offering only http/1.1 (an ALPN mismatch for a client requiring h2).
// stall: TCP that accepts and never answers (a TLS handshake that never completes).
//
// Commands on standard input: `stats` prints `STATS {json}`; `quit` exits.
//
// Every request is checked (POST, https, the expected :authority, content-type
// application/grpc, te trailers, one well-formed uncompressed message); a bad request is
// answered with grpc-status 13 and counted in `bad`. The method name selects the case,
// e.g. /t.T/echo, /t.T/status.5, /t.T/slow.300 (see `cases` below).
'use strict';
const http2 = require('http2');
const tls = require('tls');
const net = require('net');
const fs = require('fs');
const path = require('path');
const readline = require('readline');

const dir = process.argv[2];
// Requests must carry :authority HOST:PORT (the main port).
const authorityHost = process.argv[3];
const pem = (f) => fs.readFileSync(path.join(dir, f));

const stats = {
  sessions: 0, live_sessions: 0, streams: 0, open_streams: 0, bad: 0,
  client_cancels: 0, client_resets: 0, goaways_sent: 0, drops: 0,
  last_bad: '', last_timeout: '', alpn_conns: 0, stall_conns: 0,
};

const tlsSockets = new Set();

function frame(msg, flag = 0, announced = null) {
  const b = Buffer.alloc(5 + msg.length);
  b[0] = flag;
  b.writeUInt32BE(announced === null ? msg.length : announced, 1);
  msg.copy(b, 5);
  return b;
}

function grpcHeaders(extra = {}) {
  return Object.assign({ ':status': 200, 'content-type': 'application/grpc' }, extra);
}

// Responds with headers, the given DATA buffers, then trailers.
function respond(stream, datas, trailers, headerExtra = {}) {
  if (stream.destroyed) return;
  stream.respond(grpcHeaders(headerExtra), { waitForTrailers: true });
  stream.on('wantTrailers', () => stream.sendTrailers(trailers));
  for (const d of datas) stream.write(d);
  stream.end();
}

// Trailers-only response.
function trailersOnly(stream, fields, status = 200) {
  if (stream.destroyed) return;
  stream.respond(Object.assign({ ':status': status, 'content-type': 'application/grpc' }, fields),
    { endStream: true });
}

function checkRequest(headers, body) {
  if (headers[':method'] !== 'POST') return 'method ' + headers[':method'];
  if (headers[':scheme'] !== 'https') return 'scheme ' + headers[':scheme'];
  if (headers[':authority'] !== authorityHost + ':' + ports.main) return 'authority ' + headers[':authority'];
  const ct = headers['content-type'] || '';
  if (ct !== 'application/grpc' && !ct.startsWith('application/grpc+')) return 'content-type ' + ct;
  if (headers['te'] !== 'trailers') return 'te ' + headers['te'];
  if (body.length < 5) return 'short body ' + body.length;
  if (body[0] !== 0) return 'flag ' + body[0];
  const n = body.readUInt32BE(1);
  if (n !== body.length - 5) return 'length ' + n + ' of ' + (body.length - 5);
  if (headers['grpc-timeout'] !== undefined && !/^[0-9]{1,8}[HMSmun]$/.test(headers['grpc-timeout'])) {
    return 'grpc-timeout ' + headers['grpc-timeout'];
  }
  return null;
}

// Per-session stream counter for the churn case.
const churn = new WeakMap();

function handle(stream, headers, body) {
  const bad = checkRequest(headers, body);
  if (bad !== null) {
    stats.bad++;
    stats.last_bad = bad;
    trailersOnly(stream, { 'grpc-status': '13', 'grpc-message': encodeURIComponent('server: bad request ' + bad) });
    return;
  }
  const msg = body.subarray(5);
  const method = (headers[':path'] || '').replace(/^\/t\.T\//, '');
  const dot = method.indexOf('.');
  const name = dot < 0 ? method : method.slice(0, dot);
  const arg = dot < 0 ? '' : method.slice(dot + 1);
  const ok = { 'grpc-status': '0' };
  switch (name) {
    case 'echo':
      return respond(stream, [frame(msg)], ok);
    case 'churn': {
      // Echo; every ARG-th stream of a connection is followed by GOAWAY and close.
      const s = stream.session;
      const k = (churn.get(s) || 0) + 1;
      churn.set(s, k);
      respond(stream, [frame(msg)], ok);
      if (k % Number(arg || 50) === 0) {
        stream.on('close', () => { stats.goaways_sent++; s.goaway(0); s.close(); });
      }
      return;
    }
    case 'meta': {
      stats.last_timeout = headers['grpc-timeout'] || '';
      const auth = headers['authorization'];
      const text = 'te=' + headers['te'] + ';ct=' + headers['content-type'] +
        ';timeout=' + (headers['grpc-timeout'] || '-') +
        ';auth=' + (auth === undefined ? '-' : auth) + ';authority=' + headers[':authority'];
      return respond(stream, [frame(msg)], { 'grpc-status': '0', 'grpc-message': encodeURIComponent(text) });
    }
    case 'status':
      // Trailers-only response with grpc-status ARG.
      return trailersOnly(stream, { 'grpc-status': arg, 'grpc-message': encodeURIComponent('fail ' + arg + ' café') });
    case 'after':
      // A whole message, then trailers with grpc-status ARG.
      return respond(stream, [frame(msg)], { 'grpc-status': arg, 'grpc-message': 'after%20' + arg });
    case 'rawmsg':
      // grpc-status 9 with a raw (already percent-encoded) grpc-message ARG.
      return trailersOnly(stream, { 'grpc-status': '9', 'grpc-message': arg });
    case 'details':
      return trailersOnly(stream, {
        'grpc-status': '6',
        'grpc-status-details-bin': Buffer.from('{"code":"CONFLICT","message":"exists"}').toString('base64').replace(/=+$/, ''),
      });
    case 'baddetails':
      return trailersOnly(stream, { 'grpc-status': '6', 'grpc-status-details-bin': '!!!!' });
    case 'nostatus':
      // A message, then trailers without grpc-status.
      return respond(stream, [frame(msg)], { 'x-other': 'yes' });
    case 'badstatus':
      return respond(stream, [frame(msg)], { 'grpc-status': arg || 'abc' });
    case 'notrailers':
      // A message, then END_STREAM on DATA: no trailers at all.
      stream.respond(grpcHeaders());
      stream.end(frame(msg));
      return;
    case 'empty200':
      // HEADERS 200 with END_STREAM and no grpc-status.
      stream.respond(grpcHeaders(), { endStream: true });
      return;
    case 'http':
      // HTTP status ARG without grpc-status.
      stream.respond({ ':status': Number(arg), 'content-type': 'text/plain' }, { endStream: true });
      return;
    case 'compressed':
      return respond(stream, [frame(msg, 1)], ok);
    case 'badflag':
      return respond(stream, [frame(msg, 2)], ok);
    case 'gzip':
      return respond(stream, [frame(msg)], ok, { 'grpc-encoding': 'gzip' });
    case 'identity':
      return respond(stream, [frame(msg)], ok, { 'grpc-encoding': 'identity' });
    case 'two':
      return respond(stream, [frame(msg), frame(msg)], ok);
    case 'partial': {
      const f = frame(msg);
      return respond(stream, [f.subarray(0, Math.max(1, f.length - 1))], ok);
    }
    case 'nomsg':
      // HEADERS, then trailers with grpc-status 0 and no message.
      return respond(stream, [], ok);
    case 'okonly':
      // Trailers-only grpc-status 0.
      return trailersOnly(stream, ok);
    case 'big':
      // A response message of ARG octets.
      return respond(stream, [frame(Buffer.alloc(Number(arg), 0x5a))], ok);
    case 'announce':
      // A prefix announcing ARG octets followed by ten.
      return respond(stream, [frame(Buffer.alloc(10, 1), 0, Number(arg))], ok);
    case 'slow':
      setTimeout(() => respond(stream, [frame(msg)], ok), Number(arg));
      return;
    case 'stall':
      // Never answers (the client must give up).
      return;
    case 'stallbody':
      // Headers, then nothing.
      stream.respond(grpcHeaders());
      return;
    case 'chunked': {
      // The echo in one-octet DATA frames.
      stream.respond(grpcHeaders(), { waitForTrailers: true });
      stream.on('wantTrailers', () => stream.sendTrailers(ok));
      const f = frame(msg);
      for (let i = 0; i < f.length; i++) stream.write(f.subarray(i, i + 1));
      stream.end();
      return;
    }
    case 'reset':
      // RST_STREAM with code ARG before any response.
      stream.close(Number(arg));
      return;
    case 'resetafter':
      // HEADERS, then RST_STREAM: NO_ERROR for ARG 0 (destroy without an error), else
      // INTERNAL_ERROR (destroy with one). (Http2Stream.close(code) would first end the
      // stream with an empty DATA frame.)
      stream.respond(grpcHeaders());
      setTimeout(() => stream.destroy(arg === '0' ? undefined : new Error('reset')), 20);
      return;
    case 'resetmid':
      // HEADERS, seven octets of a message, then RST_STREAM NO_ERROR.
      stream.respond(grpcHeaders());
      stream.write(frame(Buffer.alloc(10, 3)).subarray(0, 7));
      setTimeout(() => stream.destroy(), 20);
      return;
    case 'endempty':
      // HEADERS, then an empty DATA frame with END_STREAM.
      stream.respond(grpcHeaders());
      setTimeout(() => stream.end(), 20);
      return;
    case 'endprefix':
      // HEADERS, a prefix announcing ten octets, END_STREAM.
      stream.respond(grpcHeaders());
      stream.end(frame(Buffer.alloc(10, 3)).subarray(0, 5));
      return;
    case 'endcut':
      // HEADERS, the first ARG octets of a framed ten-octet message, END_STREAM.
      stream.respond(grpcHeaders());
      stream.end(frame(Buffer.alloc(10, 3)).subarray(0, Number(arg)));
      return;
    case 'goaway': {
      // The echo, then GOAWAY and a graceful close of the connection.
      const s = stream.session;
      respond(stream, [frame(msg)], ok);
      stream.on('close', () => { stats.goaways_sent++; s.goaway(0); s.close(); });
      return;
    }
    case 'refuse': {
      // GOAWAY whose last stream id is below this stream: the stream was not processed.
      const s = stream.session;
      stats.goaways_sent++;
      s.goaway(0, stream.id > 2 ? stream.id - 2 : 0);
      setTimeout(() => { stream.close(0); s.close(); }, 20);
      return;
    }
    case 'dropbefore': {
      // Closes the connection before any response.
      stats.drops++;
      dropSocket(stream.session);
      return;
    }
    case 'dropafter': {
      stats.drops++;
      stream.respond(grpcHeaders());
      stream.write(frame(msg).subarray(0, 3));
      setTimeout(() => dropSocket(stream.session), 20);
      return;
    }
    case 'destroy':
      // Http2Session.destroy(): GOAWAY then close, mid-call.
      stats.drops++;
      stream.session.destroy();
      return;
    default:
      return trailersOnly(stream, { 'grpc-status': '12', 'grpc-message': 'unknown%20method' });
  }
}

// Closes the TLS connection under `session` without HTTP/2 shutdown.
function dropSocket(session) {
  const port = session.socket && session.socket.remotePort;
  for (const s of tlsSockets) {
    if (s.remotePort === port) {
      s.destroy();
      return;
    }
  }
  session.destroy();
}

const server = http2.createSecureServer({
  key: pem('server.key'), cert: pem('server.pem'), ca: pem('ca.pem'),
  requestCert: true, rejectUnauthorized: true, minVersion: 'TLSv1.3', allowHTTP1: false,
});
server.on('secureConnection', (s) => {
  tlsSockets.add(s);
  s.on('close', () => tlsSockets.delete(s));
});
server.on('session', (s) => {
  stats.sessions++;
  stats.live_sessions++;
  s.on('close', () => { stats.live_sessions--; });
  s.on('error', () => {});
});
server.on('stream', (stream, headers) => {
  stats.streams++;
  stats.open_streams++;
  const chunks = [];
  let answered = false;
  stream.on('error', () => {});
  stream.on('data', (c) => chunks.push(c));
  stream.on('end', () => { answered = true; handle(stream, headers, Buffer.concat(chunks)); });
  stream.on('close', () => {
    stats.open_streams--;
    if (stream.rstCode === 8 && !stream.sentHeaders) stats.client_cancels++;
    else if (stream.rstCode === 8) stats.client_cancels++;
    if (stream.rstCode !== 0 && stream.rstCode !== 8) stats.client_resets++;
  });
});
server.on('error', (e) => { console.log('SERVER ERROR ' + e.message); });

const alpn = tls.createServer({
  key: pem('server.key'), cert: pem('server.pem'), minVersion: 'TLSv1.3', ALPNProtocols: ['http/1.1'],
}, (s) => { stats.alpn_conns++; s.on('error', () => {}); s.end(); });
alpn.on('tlsClientError', () => {});

const held = new Set();
const stall = net.createServer((s) => {
  stats.stall_conns++;
  held.add(s);
  s.on('error', () => {});
  s.on('close', () => held.delete(s));
});

let pending = 3;
const ports = {};
function listening(name, srv) {
  ports[name] = srv.address().port;
  if (--pending === 0) console.log('PORTS main=' + ports.main + ' alpn=' + ports.alpn + ' stall=' + ports.stall);
}
server.listen(0, '127.0.0.1', () => listening('main', server));
alpn.listen(0, '127.0.0.1', () => listening('alpn', alpn));
stall.listen(0, '127.0.0.1', () => listening('stall', stall));

readline.createInterface({ input: process.stdin }).on('line', (line) => {
  if (line === 'stats') console.log('STATS ' + JSON.stringify(stats));
  if (line === 'quit') {
    for (const s of held) s.destroy();
    process.exit(0);
  }
}).on('close', () => process.exit(0));
