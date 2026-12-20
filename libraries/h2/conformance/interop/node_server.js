// A real HTTP/2 peer for the h2 client engine: Node's built-in http2 module (nghttp2).
// Listens on 127.0.0.1 only. Prints {"port": N} first, then one JSON line per event.
//
//   node node_server.js            cleartext HTTP/2 with prior knowledge (h2c)
//   node node_server.js DIR        TLS 1.3, ALPN h2, client certificate required; DIR holds
//                                  ca.pem, server.pem, server.key (generated locally)
//
// Routes (all respond with content-type application/grpc and gRPC-style trailers):
//   /echo        the request body back, trailers grpc-status 0
//   /big/N       N octets (i % 251), trailers grpc-status 0
//   /sink        the number of request octets received, as decimal text
//   /cancel      response headers at once, then RST_STREAM CANCEL (client side still open)
//   /ping        the server PINGs the client, then responds
//   /settings    the server changes SETTINGS_INITIAL_WINDOW_SIZE and MAX_FRAME_SIZE
//   /fail        trailers-only response with grpc-status 13
//   /goaway      responds, then sends GOAWAY(NO_ERROR)
'use strict';
const http2 = require('http2');
const fs = require('fs');
const path = require('path');

function log(obj) {
  process.stdout.write(JSON.stringify(obj) + '\n');
}

const dir = process.argv[2];
let server;
if (dir) {
  server = http2.createSecureServer({
    key: fs.readFileSync(path.join(dir, 'server.key')),
    cert: fs.readFileSync(path.join(dir, 'server.pem')),
    ca: fs.readFileSync(path.join(dir, 'ca.pem')),
    requestCert: true,
    rejectUnauthorized: true,
    minVersion: 'TLSv1.3',
    allowHTTP1: false,
  });
} else {
  server = http2.createServer();
}

server.on('session', (session) => {
  const sock = session.socket;
  const info = { event: 'session' };
  if (dir) {
    info.alpn = sock.alpnProtocol;
    info.protocol = sock.getProtocol();
    const peer = sock.getPeerCertificate();
    info.client_cn = peer && peer.subject ? peer.subject.CN : null;
    info.authorized = sock.authorized;
  }
  log(info);
  session.on('error', (e) => log({ event: 'session-error', message: String(e) }));
  session.on('goaway', (code, last) => log({ event: 'goaway-received', code: code, last: last }));
  session.on('frameError', (type, code, id) => log({ event: 'frame-error', type: type, code: code, id: id }));
  session.on('close', () => log({ event: 'session-close' }));
});

function grpcHeaders() {
  return { ':status': 200, 'content-type': 'application/grpc' };
}

function withTrailers(stream, trailers) {
  stream.on('wantTrailers', () => stream.sendTrailers(trailers));
}

server.on('stream', (stream, headers) => {
  const plain = {};
  for (const k of Object.keys(headers)) {
    plain[k] = headers[k];
  }
  log({ event: 'request', id: stream.id, headers: plain });
  stream.on('error', (e) => log({ event: 'stream-error', id: stream.id, message: String(e) }));
  const p = headers[':path'] || '';
  if (p === '/cancel') {
    // The client keeps its side open (a streaming call); the server cancels it.
    stream.respond(grpcHeaders());
    stream.on('data', () => {});
    setTimeout(() => stream.close(http2.constants.NGHTTP2_CANCEL), 20);
    return;
  }
  const chunks = [];
  let total = 0;
  stream.on('data', (d) => {
    total += d.length;
    if (p === '/echo') {
      chunks.push(d);
    }
  });
  stream.on('end', () => {
    log({ event: 'request-end', id: stream.id, octets: total });
    if (p === '/echo') {
      stream.respond(grpcHeaders(), { waitForTrailers: true });
      withTrailers(stream, { 'grpc-status': '0', 'grpc-message': 'echo' });
      stream.end(Buffer.concat(chunks));
    } else if (p.startsWith('/big/')) {
      const n = parseInt(p.slice(5), 10);
      const body = Buffer.alloc(n);
      for (let i = 0; i < n; i++) body[i] = i % 251;
      stream.respond(grpcHeaders(), { waitForTrailers: true });
      withTrailers(stream, { 'grpc-status': '0' });
      stream.end(body);
    } else if (p === '/sink') {
      stream.respond(grpcHeaders(), { waitForTrailers: true });
      withTrailers(stream, { 'grpc-status': '0' });
      stream.end(String(total));
    } else if (p === '/ping') {
      const ok = stream.session.ping(Buffer.from('nodeping'), (err, ms, payload) => {
        log({ event: 'pong', error: err ? String(err) : null, payload: payload ? payload.toString() : null });
        stream.respond(grpcHeaders(), { waitForTrailers: true });
        withTrailers(stream, { 'grpc-status': '0' });
        stream.end('pinged');
      });
      log({ event: 'ping-sent', ok: ok });
    } else if (p === '/settings') {
      stream.session.settings({ initialWindowSize: 100000, maxFrameSize: 20000 }, (err) => {
        log({ event: 'settings-acked', error: err ? String(err) : null });
        stream.respond(grpcHeaders(), { waitForTrailers: true });
        withTrailers(stream, { 'grpc-status': '0' });
        stream.end('settings');
      });
    } else if (p === '/fail') {
      stream.respond({ ':status': 200, 'content-type': 'application/grpc', 'grpc-status': '13', 'grpc-message': 'boom' }, { endStream: true });
    } else if (p === '/goaway') {
      const session = stream.session;
      const id = stream.id;
      stream.respond(grpcHeaders(), { endStream: true });
      setTimeout(() => session.goaway(http2.constants.NGHTTP2_NO_ERROR, id, Buffer.from('bye')), 20);
    } else {
      stream.respond({ ':status': 404 }, { endStream: true });
    }
  });
});

server.listen(0, '127.0.0.1', () => {
  log({ port: server.address().port });
});
