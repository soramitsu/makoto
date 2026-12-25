// Kasumi-shaped gRPC test server for the kasumi_client conformance run, loopback only.
// Node's `http2`; protobuf replies and gRPC frames are written by hand.
//
//   node server.js PKI_DIR
//
// Prints `PORT p`. The case is chosen by the request: field 1 of the request message
// (request_json, batch_json, idempotency key; for Get the id, field 2; for capacity
// admission the JSON member `batch.case`; a ReadSnapshot whose request_json is JSON is a
// point read and the document id picks the case). Standard input: `reset` clears the
// per-case call counters, `stats` prints `STATS {json}`, `mark KEY` clears one key's arrival
// times, `token T` makes T the bearer that is accepted from then on, `quit` exits.
'use strict';
const http2 = require('http2');
const fs = require('fs');
const path = require('path');
const readline = require('readline');

const dir = process.argv[2];
const pem = (f) => fs.readFileSync(path.join(dir, f));
let TOKEN = 'Bearer conformance-token';
const CONTRACT = 'kasumi.write-receipt.v1';
const stats = { calls: {}, bad_auth: 0, timeouts: {}, arrivals: {} };

// grpc-timeout ("<digits><unit>") in milliseconds, or null when absent or malformed.
function timeoutMs(v) {
  const m = /^([0-9]{1,8})([HMSmun])$/.exec(v || '');
  if (!m) return null;
  const scale = { H: 3600000, M: 60000, S: 1000, m: 1, u: 0.001, n: 0.000001 }[m[2]];
  return Number(m[1]) * scale;
}

// When each attempt of a key arrived and the smallest grpc-timeout it carried, so that the
// harness can show that no attempt of a retry loop starts after the loop's deadline.
function arrive(key, headers) {
  const now = Date.now();
  const a = stats.arrivals[key] || (stats.arrivals[key] = { first: now, last: now, n: 0, min_timeout_ms: null, untimed: 0 });
  a.last = now;
  a.n++;
  const t = timeoutMs(headers['grpc-timeout']);
  if (t === null) a.untimed++;
  else if (a.min_timeout_ms === null || t < a.min_timeout_ms) a.min_timeout_ms = t;
}

// ---- protobuf writing
function varint(n) {
  const out = [];
  let v = BigInt(n);
  while (v >= 128n) { out.push(Number((v & 127n) | 128n)); v >>= 7n; }
  out.push(Number(v));
  return Buffer.from(out);
}
const key = (num, wt) => varint((num << 3) | wt);
const bytesField = (num, b) => Buffer.concat([key(num, 2), varint(b.length), Buffer.from(b)]);
const intField = (num, v) => Buffer.concat([key(num, 0), varint(v)]);
const msg = (...parts) => Buffer.concat(parts);

// ---- protobuf reading: the payload of field `num` (wire type 2), first occurrence.
function field(buf, num) {
  let i = 0;
  while (i < buf.length) {
    let k = 0n, s = 0n;
    for (;;) { const b = buf[i++]; k |= BigInt(b & 127) << s; s += 7n; if (b < 128) break; }
    const n = Number(k >> 3n), wt = Number(k & 7n);
    if (wt === 0) { while (buf[i++] >= 128); continue; }
    if (wt !== 2) return null;
    let len = 0n; s = 0n;
    for (;;) { const b = buf[i++]; len |= BigInt(b & 127) << s; s += 7n; if (b < 128) break; }
    const start = i, end = i + Number(len);
    if (n === num) return buf.subarray(start, end);
    i = end;
  }
  return Buffer.alloc(0);
}

function receipt(revision, paths, entryRev = revision, contract = CONTRACT) {
  const parts = [];
  if (revision) parts.push(intField(1, revision));
  if (contract) parts.push(bytesField(2, contract));
  for (const p of paths) parts.push(bytesField(3, msg(bytesField(1, p), intField(2, entryRev))));
  return msg(...parts);
}
const scope = (t, i, p) => msg(bytesField(1, t), bytesField(2, i), bytesField(3, p));
const document = (id, version, body) => msg(bytesField(1, id), intField(2, version), bytesField(3, body));

function details(code, message = 'fixture') {
  return Buffer.from(JSON.stringify({ code, message })).toString('base64').replace(/=+$/, '');
}

function reply(stream, body) {
  if (stream.destroyed) return;
  const f = Buffer.alloc(5 + body.length);
  f.writeUInt32BE(body.length, 1);
  body.copy(f, 5);
  stream.respond({ ':status': 200, 'content-type': 'application/grpc' }, { waitForTrailers: true });
  stream.on('wantTrailers', () => stream.sendTrailers({ 'grpc-status': '0' }));
  stream.end(f);
}
function status(stream, code, db) {
  if (stream.destroyed) return;
  const h = { ':status': 200, 'content-type': 'application/grpc', 'grpc-status': String(code), 'grpc-message': 'fixture' };
  if (db) h['grpc-status-details-bin'] = details(db);
  stream.respond(h, { endStream: true });
}

const TARGETS = ['/a/b', '/a/c'];
const capacity = (stream) => status(stream, 8, 'RESOURCE_EXHAUSTED');

function count(name) {
  stats.calls[name] = (stats.calls[name] || 0) + 1;
  return stats.calls[name];
}

// A point read: the reply `kc_snapshot::point_reply` checks, whole or with one thing wrong.
const INCARNATION = '00000000-0000-0000-0000-000000000002';
function point(stream, text) {
  let q;
  try { q = JSON.parse(text); } catch (e) { return status(stream, 3, 'INVALID_ARGUMENT'); }
  const id = q.documents && q.documents[0] && q.documents[0].id;
  // serde_json's form of the request, byte for byte.
  const want = JSON.stringify({ documents: [{ collection: 'c', id }], queries: [], time_bounds: null });
  if (text !== want) { stats.bad_point = (stats.bad_point || 0) + 1; return status(stream, 3, 'INVALID_ARGUMENT'); }
  const n = count('point:' + id);
  const doc = { body: { a: 1 }, id, version: 5 };
  const r = { collection_epochs: {}, documents: [{ document: doc, key: { collection: 'c', id } }], incarnation: INCARNATION,
    policy_epoch: 3, queries: [], revision: 10, schema_epoch: 4, trusted_leader_time_ms: null };
  switch (id) {
    case 'doc': break;
    case 'none': r.documents[0].document = null; break;
    case 'otherkey': r.documents[0].key.id = 'zzz'; break;
    case 'otherid': doc.id = 'zzz'; break;
    case 'newer': doc.version = 11; break;
    case 'version0': doc.version = 0; break;
    case 'otherinc': r.incarnation = '00000000-0000-0000-0000-000000000003'; break;
    case 'unknown': r.extra = 1; break;
    case 'leadertime': r.trusted_leader_time_ms = 5; break;
    case 'two': r.documents.push(r.documents[0]); break;
    case 'nodocs': r.documents = []; break;
    case 'cap1': if (n <= 1) return capacity(stream); break;
    case 'deep': doc.body = JSON.parse('['.repeat(70) + ']'.repeat(70)); if (n > 1) return status(stream, 14, 'UNAVAILABLE'); break;
    default: return status(stream, 12, null);
  }
  return reply(stream, bytesField(1, JSON.stringify(r)));
}

const handlers = {
  ReadSnapshot(stream, req, headers) {
    const c = field(req, 1).toString();
    if (c.startsWith('{')) return point(stream, c);
    const n = count('snap:' + c);
    arrive('snap:' + c, headers);
    const json = (s) => reply(stream, bytesField(1, s));
    switch (c) {
      case 'ok': return json('{"revision":1}');
      case 'big': return json('x'.repeat(5000));
      case 'empty': return reply(stream, Buffer.alloc(0));
      case 'trailing': return reply(stream, msg(bytesField(1, '{}'), Buffer.from([0])));
      case 'cap2': return n <= 2 ? capacity(stream) : json('{"revision":2}');
      case 'audit1': return n <= 1 ? status(stream, 14, 'AUDIT_UNAVAILABLE') : json('{"revision":3}');
      case 'unavail': return status(stream, 14, 'UNAVAILABLE');
      case 'capforever': return capacity(stream);
      case 'index': return status(stream, 9, 'INDEX_REQUIRED');
      case 'nodetails': return status(stream, 8, null);
      default: return status(stream, 12, null);
    }
  },
  Query(stream, req) {
    const c = field(req, 1).toString();
    const row = (id, v) => bytesField(2, bytesField(1, document(id, v, '{}')));
    switch (c) {
      case 'rows': return reply(stream, msg(intField(1, 10), row('r1', 3), row('r2', 10)));
      case 'future': return reply(stream, msg(intField(1, 10), row('r1', 11)));
      case 'both': return reply(stream, msg(intField(1, 10), row('r1', 3), bytesField(3, '{}')));
      case 'noid': return reply(stream, msg(intField(1, 10), bytesField(2, bytesField(1, msg(intField(2, 3), bytesField(3, '{}'))))));
      case 'aggcursor': return reply(stream, msg(intField(1, 10), bytesField(3, '{}'), bytesField(4, 'c')));
      case 'unknownfield': return reply(stream, msg(intField(1, 10), intField(9, 1)));
      default: return status(stream, 12, null);
    }
  },
  Get(stream, req) {
    const id = field(req, 2).toString();
    switch (id) {
      case 'doc': return reply(stream, bytesField(1, document('doc', 5, '{"a":1}')));
      case 'other': return reply(stream, bytesField(1, document('zzz', 5, '{}')));
      case 'v0': return reply(stream, bytesField(1, msg(bytesField(1, 'v0'), bytesField(3, '{}'))));
      case 'none': return reply(stream, Buffer.alloc(0));
      default: return status(stream, 5, 'NOT_FOUND');
    }
  },
  Mutate(stream, req) {
    const c = field(req, 1).toString();
    const n = count('mutate:' + c);
    switch (c) {
      case 'ok': return reply(stream, receipt(7, TARGETS));
      case 'badcontract': return reply(stream, receipt(7, TARGETS, 7, 'kasumi.write-receipt.v0'));
      case 'rev0': return reply(stream, receipt(0, TARGETS, 0));
      case 'unsorted': return reply(stream, receipt(7, ['/a/c', '/a/b']));
      case 'extra': return reply(stream, receipt(7, ['/a/b', '/a/c', '/a/d']));
      case 'missing': return reply(stream, receipt(7, ['/a/b']));
      case 'entryrev': return reply(stream, receipt(7, TARGETS, 6));
      case 'badpath': return reply(stream, receipt(7, ['/a/b', '/a/c/d']));
      case 'escaped': return reply(stream, receipt(7, ['/a/~1x', '/a~0/y']));
      case 'cap1ok': return n <= 1 ? capacity(stream) : reply(stream, receipt(8, TARGETS));
      case 'failcommitted': case 'failnone': case 'failconflict': case 'failrejected':
        return status(stream, 14, 'UNAVAILABLE');
      case 'slow':
        setTimeout(() => reply(stream, receipt(7, TARGETS)), 30000);
        return;
      default: return status(stream, 12, null);
    }
  },
  Receipt(stream, req, headers) {
    const k = field(req, 1).toString();
    stats.timeouts[k] = headers['grpc-timeout'] || '-';
    const sc = scope('t', 'inc-1', 'p');
    switch (k) {
      case 'failcommitted': case 'slow':
        return reply(stream, msg(bytesField(1, receipt(9, TARGETS)), bytesField(3, 'd'), bytesField(4, sc)));
      case 'failnone': return reply(stream, Buffer.alloc(0));
      case 'failconflict':
        return reply(stream, msg(bytesField(2, msg(bytesField(1, 'CONFLICT'), bytesField(2, 'x'))), bytesField(3, 'd'), bytesField(4, sc)));
      case 'failrejected':
        return reply(stream, msg(bytesField(2, msg(bytesField(1, 'SEALED'), bytesField(2, 'x'))), bytesField(3, 'd'), bytesField(4, sc)));
      case 'badcode':
        return reply(stream, msg(bytesField(2, msg(bytesField(1, 'NOPE'), bytesField(2, 'x'))), bytesField(3, 'd'), bytesField(4, sc)));
      case 'otherscope':
        return reply(stream, msg(bytesField(1, receipt(9, TARGETS)), bytesField(3, 'd'), bytesField(4, scope('x', 'inc-1', 'p'))));
      case 'otherdigest':
        return reply(stream, msg(bytesField(1, receipt(9, TARGETS)), bytesField(3, 'e'), bytesField(4, sc)));
      case 'nonedigest': return reply(stream, bytesField(3, 'd'));
      case 'othertargets':
        return reply(stream, msg(bytesField(1, receipt(9, ['/a/b'])), bytesField(3, 'd'), bytesField(4, sc)));
      default: return status(stream, 12, null);
    }
  },
  AdmitMutationCapacity(stream, req) {
    let c = '';
    try { c = JSON.parse(field(req, 1).toString()).batch.case; } catch (e) { c = ''; }
    const n = count('admit:' + c);
    const base = { tenant: 't', incarnation: 'inc-1', revision: 9, policy_epoch: 3, schema_epoch: 4, batch_digest: 'd' };
    const json = (o) => reply(stream, bytesField(1, typeof o === 'string' ? o : JSON.stringify(o)));
    switch (c) {
      case 'ok': return json(base);
      case 'tenant': return json(Object.assign({}, base, { tenant: 'u' }));
      case 'epoch0': return json(Object.assign({}, base, { policy_epoch: 0 }));
      case 'unknownfield': return json(Object.assign({}, base, { extra: 1 }));
      case 'noassert': return json(Object.assign({}, base, { policy_epoch: 5 }));
      case 'digest': return json(Object.assign({}, base, { batch_digest: 'e' }));
      case 'incarnation': return json(Object.assign({}, base, { incarnation: 'inc-2' }));
      case 'big': return json(Object.assign({}, base, { tenant: 't'.repeat(4100) }));
      case 'duplicate': return json('{"tenant":"t","tenant":"t","incarnation":"inc-1","revision":9,"policy_epoch":3,"schema_epoch":4,"batch_digest":"d"}');
      case 'cap1': case 'cap1s': return n <= 1 ? capacity(stream) : json(base);
      default: return status(stream, 12, null);
    }
  },
  BeginStagedTransaction(stream) { return reply(stream, receipt(4, ['/s/1'])); },
  AppendStagedChunk(stream) { return reply(stream, receipt(0, [])); },
  StagedTransactionStatus(stream) { return reply(stream, bytesField(1, '{"state":"open"}')); },
  Collections(stream) { return reply(stream, msg(bytesField(1, '{"name":"a"}'), bytesField(1, '{"name":"b"}'))); },
  CloseSnapshotLease(stream) { return reply(stream, Buffer.alloc(0)); },
  ReadChangeFeed(stream) { return reply(stream, bytesField(1, '{"changes":[]}')); },
};

const server = http2.createSecureServer({
  key: pem('server.key'), cert: pem('server.pem'), ca: pem('ca.pem'),
  requestCert: true, rejectUnauthorized: true, minVersion: 'TLSv1.3', allowHTTP1: false,
});
server.on('session', (s) => s.on('error', () => {}));
server.on('stream', (stream, headers) => {
  const chunks = [];
  stream.on('error', () => {});
  stream.on('data', (c) => chunks.push(c));
  stream.on('end', () => {
    if (headers.authorization !== TOKEN) {
      stats.bad_auth++;
      return status(stream, 16, 'UNAUTHORIZED');
    }
    const body = Buffer.concat(chunks);
    const req = body.subarray(5);
    const name = (headers[':path'] || '').replace('/kasumi.v1.KasumiData/', '');
    const h = handlers[name];
    if (!h) return status(stream, 12, null);
    h(stream, req, headers);
  });
});
server.listen(0, '127.0.0.1', () => console.log('PORT ' + server.address().port));

readline.createInterface({ input: process.stdin }).on('line', (line) => {
  if (line === 'reset') { stats.calls = {}; console.log('RESET'); }
  if (line === 'stats') console.log('STATS ' + JSON.stringify(stats));
  if (line.startsWith('mark ')) { delete stats.arrivals[line.slice(5)]; console.log('MARKED'); }
  if (line.startsWith('token ')) { TOKEN = 'Bearer ' + line.slice(6); console.log('TOKEN'); }
  if (line === 'quit') process.exit(0);
}).on('close', () => process.exit(0));
