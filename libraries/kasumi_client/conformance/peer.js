// A scripted Kasumi peer for the services' loopback runs: one tenant's documents, read sets,
// receipts, snapshots and paged queries, with faults on request. Node built-ins only, mutual
// TLS 1.3 on 127.0.0.1, throwaway PKI (../../tonic/conformance/make_certs.sh). It was built
// from fi_store/shell/conformance/push_server.js and fi_cases/conformance/live/peer.js, with
// what each lacked taken from the Kasumi source (revision ec0e5db0); ../NOTES.md, "The shared
// peer", says what each checks and what this one leaves out. peer_test.js tests it.
//
//   node peer.js PKI_DIR [--token T] [--incarnation I] [--tenant T] [--principal P]
//                [--policy-epoch N] [--schema-epoch N] [--collections A,B] [--log]
//
// Defaults: token `peer-token`, incarnation 00000000-0000-0000-0000-000000000002, tenant `t`,
// principal `p`, both epochs 1. With --collections any other collection is NOT_FOUND, as in
// Kasumi; without it every named collection exists.
//
// Prints `PORT p`. Standard input, one command a line, each answered by one line:
//   reset                   empties the store, receipts, faults and statistics      -> RESET
//   put COLL ID B64         stores a raw JSON body at the next revision            -> PUT version
//   puts COLL B64           the same for a JSON array of [id, body] pairs          -> PUTS n
//   doc COLL ID             DOC version body | DOC none
//   interfere COLL ID N [B64]  before each of the next N batches that write COLL/ID another
//                           writer stores the body B64 (default: the one there, or {})  -> OK
//   fault RPC MODE [N]      the next N (default 1) calls of RPC misbehave           -> FAULT
//   token T                 only `Bearer T` is accepted from now on                 -> TOKEN
//   stats                   STATS {json}
//   quit
// Fault modes. Any RPC: `status:GRPC:CODE` (CODE `-`: no Kasumi code), `capacity`
// (RESOURCE_EXHAUSTED), `audit` (AUDIT_UNAVAILABLE), `stall` (never answers), `drop` (the
// connection is destroyed). ReadSnapshot: `otherkey`, `v0`, `newer`, `otherinc`, `extra`.
// Mutate: `conflict`, `sealed` (rejected and retained), `lost` (applied, UNAVAILABLE),
// `lostnone` (not applied, no receipt, UNAVAILABLE), `badreceipt` (applied, the receipt names
// another document). Receipt: `none`, `otherdigest`, `otherscope`. Query: `repeatcursor`,
// `emptycursor`, `badbody`, `duprow`.
// With --log every ReadSnapshot, Mutate and Query answer is also printed as
// `REPLY RPC <request JSON base64> <reply message base64>`.
//
// Statistics: calls and faults per RPC, applied, rejected (by code), replayed, interfered,
// bad_auth, refused (requests Kasumi's decoder would refuse, with the reason), noncanonical
// (batches whose text is not the typed batch's own serialization: their digest is not the one
// a client that hashes its text keeps), untimed (calls without grpc-timeout, by RPC),
// last_read_set and last_targets.
'use strict';
const http2 = require('http2');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const readline = require('readline');

const CONTRACT = 'kasumi.write-receipt.v1';
const GRPC = {
  INVALID_ARGUMENT: 3, SCHEMA_VIOLATION: 3, UNAUTHORIZED: 16, FORBIDDEN: 7, NOT_FOUND: 5, ALREADY_EXISTS: 6, CONFLICT: 10,
  QUOTA_EXCEEDED: 8, RESOURCE_EXHAUSTED: 8, INDEX_REQUIRED: 9, CURSOR_EXPIRED: 9, SEALED: 9, UNAVAILABLE: 14, UNKNOWN_OUTCOME: 14,
  AUDIT_UNAVAILABLE: 14, CORRUPTION: 15,
}; // kasumi-server api.rs `status`

function options(argv) {
  const o = { token: 'peer-token', incarnation: '00000000-0000-0000-0000-000000000002', tenant: 't', principal: 'p',
    'policy-epoch': '1', 'schema-epoch': '1', collections: null, log: false };
  for (let i = 0; i < argv.length; i++) {
    const name = argv[i].replace(/^--/, '');
    if (!argv[i].startsWith('--') || !(name in o)) throw new Error('unknown option ' + argv[i]);
    if (name === 'log') o.log = true;
    else if (++i >= argv.length) throw new Error(argv[i - 1] + ' needs a value');
    else o[name] = argv[i];
  }
  o.policy = Number(o['policy-epoch']);
  o.schema = Number(o['schema-epoch']);
  o.collections = o.collections && new Set(o.collections.split(','));
  return o;
}

class Refused extends Error {
  constructor(code, message) { super(message); this.code = code; }
}
const refuse = (code, message) => { throw new Refused(code, message); };
const invalid = (message) => refuse('INVALID_ARGUMENT', message);

// ---- JSON that keeps numbers as written (Kasumi's are arbitrary-precision) and refuses a
// repeated member. A node is { t, v, raw }: t null, bool, num, str, arr or obj; v the value
// (num: BigInt for an integer, else Number; obj: a Map); raw its source text.
function parseJson(bytes) {
  let s;
  try { s = new TextDecoder('utf-8', { fatal: true }).decode(bytes); } catch (e) { invalid('not UTF-8'); }
  let i = 0;
  const fail = (what) => invalid('JSON: ' + what + ' at ' + i);
  const space = () => { while (i < s.length && ' \t\n\r'.includes(s[i])) i++; };
  function string() {
    const m = /"(?:[^"\\\u0000-\u001f]|\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4}))*"/y;
    m.lastIndex = i;
    const r = m.exec(s);
    if (!r) fail('bad string');
    i = m.lastIndex;
    return JSON.parse(r[0]);
  }
  function value(depth) {
    if (depth > 128) fail('too deep');
    space();
    const from = i;
    const node = (t, v) => ({ t, v, raw: s.slice(from, i) });
    const c = s[i];
    if (c === '{') {
      const v = new Map();
      i++; space();
      if (s[i] === '}') { i++; return node('obj', v); }
      for (;;) {
        space();
        const k = string();
        if (v.has(k)) fail('member ' + JSON.stringify(k) + ' twice');
        space();
        if (s[i++] !== ':') fail('expected :');
        v.set(k, value(depth + 1));
        space();
        const d = s[i++];
        if (d === '}') return node('obj', v);
        if (d !== ',') fail('expected , or }');
      }
    }
    if (c === '[') {
      const v = [];
      i++; space();
      if (s[i] === ']') { i++; return node('arr', v); }
      for (;;) {
        v.push(value(depth + 1));
        space();
        const d = s[i++];
        if (d === ']') return node('arr', v);
        if (d !== ',') fail('expected , or ]');
      }
    }
    if (c === '"') { const v = string(); return node('str', v); }
    for (const [w, t, v] of [['null', 'null', null], ['true', 'bool', true], ['false', 'bool', false]]) {
      if (s.startsWith(w, i)) { i += w.length; return node(t, v); }
    }
    const m = /-?(?:0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?/y;
    m.lastIndex = i;
    const r = m.exec(s);
    if (!r) fail('unexpected text');
    i = m.lastIndex;
    return node('num', r[1] || r[2] ? Number(r[0]) : BigInt(r[0]));
  }
  const v = value(0);
  space();
  if (i !== s.length) fail('text after the value');
  return v;
}

// serde_json's string escapes.
const SHORT = { '"': '\\"', '\\': '\\\\', '\b': '\\b', '\f': '\\f', '\n': '\\n', '\r': '\\r', '\t': '\\t' };
const quote = (s) => '"' + s.replace(/["\\\u0000-\u001f]/g, (c) => SHORT[c] || '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0')) + '"';
const byBytes = (a, b) => Buffer.compare(Buffer.from(a), Buffer.from(b));
// `CanonicalJsonValue`: members sorted, no space, numbers as written.
function canonical(n) {
  if (n.t === 'obj') return '{' + [...n.v.keys()].sort(byBytes).map((k) => quote(k) + ':' + canonical(n.v.get(k))).join(',') + '}';
  if (n.t === 'arr') return '[' + n.v.map(canonical).join(',') + ']';
  return n.t === 'str' ? quote(n.v) : n.raw;
}

// ---- typed requests: `deny_unknown_fields`, each member of its type.
function members(n, what, required, optional = []) {
  if (n.t !== 'obj') invalid(what + ' is not an object');
  for (const k of n.v.keys()) if (!required.includes(k) && !optional.includes(k)) invalid(what + ': unknown field ' + k);
  for (const k of required) if (!n.v.has(k)) invalid(what + ': missing field ' + k);
  return (k) => n.v.get(k);
}
const str = (n, what) => (n.t === 'str' ? n.v : invalid(what + ' is not a string'));
const list = (n, what) => (n.t === 'arr' ? n.v : invalid(what + ' is not an array'));
const u64 = (n, what) => (n.t === 'num' && typeof n.v === 'bigint' && n.v >= 0n && n.v < 1n << 64n && n.raw[0] !== '-' ? n.v : invalid(what + ' is not a u64'));
function name(n, what) { // kasumi-types `validate_name`
  const s = str(n, what), size = Buffer.byteLength(s);
  if (size === 0 || size > 256 || /[\u0000-\u001f\u007f-\u009f]/.test(s)) invalid(what + ': name must contain 1-256 bytes without control characters');
  return s;
}
// `"any"`, `"absent"` or `{"version": n}`.
function precondition(n, any, what) {
  if (n.t === 'str' && (n.v === 'absent' || (any && n.v === 'any'))) return n.v;
  if (n.t !== 'obj') invalid(what + ' is not a precondition');
  return u64(members(n, what, ['version'])('version'), what);
}
const conditionText = (c) => (typeof c === 'bigint' ? '{"version":' + c + '}' : quote(c));

// The typed batch and `text`, its own serialization: what `MutationBatch::digest` hashes.
function parseBatch(bytes) {
  const root = parseJson(bytes);
  const f = members(root, 'batch', ['idempotency_key', 'operations'], ['read_set']);
  const batch = { key: str(f('idempotency_key'), 'idempotency_key'), readSet: [], ops: [] };
  const reads = [];
  for (const n of f('read_set') ? list(f('read_set'), 'read_set') : []) {
    const kind = n.t === 'obj' && n.v.get('kind') ? str(n.v.get('kind'), 'kind') : invalid('read assertion without kind');
    let a, text;
    if (kind === 'before' || kind === 'not_before') {
      const k = kind === 'before' ? 'not_after_ms' : 'not_before_ms';
      a = { kind, at: u64(members(n, kind, ['kind', k])(k), k) };
      text = quote(k) + ':' + a.at;
    } else if (kind === 'snapshot') {
      const g = members(n, kind, ['kind', 'incarnation', 'policy_epoch', 'schema_epoch']);
      a = { kind, incarnation: str(g('incarnation'), 'incarnation'), policy: u64(g('policy_epoch'), 'policy_epoch'), schema: u64(g('schema_epoch'), 'schema_epoch') };
      text = '"incarnation":' + quote(a.incarnation) + ',"policy_epoch":' + a.policy + ',"schema_epoch":' + a.schema;
    } else if (kind === 'document') {
      const g = members(n, kind, ['kind', 'collection', 'id', 'expected']);
      a = { kind, collection: str(g('collection'), 'collection'), id: str(g('id'), 'id'), expected: precondition(g('expected'), false, 'expected') };
      text = '"collection":' + quote(a.collection) + ',"id":' + quote(a.id) + ',"expected":' + conditionText(a.expected);
    } else if (kind === 'collection') {
      const g = members(n, kind, ['kind', 'collection', 'data_epoch']);
      a = { kind, collection: str(g('collection'), 'collection'), epoch: u64(g('data_epoch'), 'data_epoch') };
      text = '"collection":' + quote(a.collection) + ',"data_epoch":' + a.epoch;
    } else invalid('unknown read assertion ' + kind);
    a.node = n;
    batch.readSet.push(a);
    reads.push('{"kind":' + quote(kind) + ',' + text + '}');
  }
  const ops = [];
  for (const n of list(f('operations'), 'operations')) {
    const op = n.t === 'obj' && n.v.get('op') ? str(n.v.get('op'), 'op') : invalid('operation without op');
    const payload = { put: 'body', patch: 'patch', delete: null }[op];
    if (payload === undefined) invalid('unknown operation ' + op);
    const g = members(n, op, ['op', 'collection', 'id'].concat(payload ? [payload] : []), ['expected']);
    const o = { op, collection: str(g('collection'), 'collection'), id: str(g('id'), 'id'), expected: g('expected') ? precondition(g('expected'), true, 'expected') : 'any' };
    let text = '{"op":' + quote(op) + ',"collection":' + quote(o.collection) + ',"id":' + quote(o.id);
    if (payload) { o.body = g(payload); text += ',' + quote(payload) + ':' + canonical(o.body); }
    if (o.expected !== 'any') text += ',"expected":' + conditionText(o.expected);
    batch.ops.push(o);
    ops.push(text + '}');
  }
  batch.text = '{"idempotency_key":' + quote(batch.key) + (reads.length ? ',"read_set":[' + reads.join(',') + ']' : '') + ',"operations":[' + ops.join(',') + ']}';
  return batch;
}

// ---- queries (kasumi-types query.rs): filters with every operator, sorting, pages.
const OPERATORS = ['eq', 'ne', 'gt', 'gte', 'lt', 'lte', 'in', 'nin', 'exists', 'contains'];
function parseFilter(n) {
  if (n.t !== 'obj') invalid('filter is not an object');
  const tests = [];
  for (const [k, c] of n.v) {
    if (k.startsWith('/')) {
      if (c.t === 'arr') invalid('filter value for ' + k);
      const ops = c.t === 'obj' ? c.v : new Map([['eq', c]]);
      if (ops.size === 0) invalid('empty condition for ' + k);
      for (const [o, v] of ops) {
        if (!OPERATORS.includes(o)) invalid('unknown operator ' + o);
        if ((o === 'in' || o === 'nin') && (v.t !== 'arr' || v.v.length === 0 || v.v.length > 256)) invalid(o + ' takes 1 to 256 values');
        if (o === 'exists' && v.t !== 'bool') invalid('exists takes a boolean');
        tests.push((body) => holds(o, at(body, k), v));
      }
    } else if (k === 'and' || k === 'or') {
      const parts = list(c, k).map(parseFilter);
      if (parts.length === 0) invalid('empty ' + k);
      tests.push(k === 'and' ? (b) => parts.every((p) => p(b)) : (b) => parts.some((p) => p(b)));
    } else if (k === 'not') {
      const part = parseFilter(c);
      tests.push((b) => !part(b));
    } else invalid('unknown filter key ' + k);
  }
  return (body) => tests.every((t) => t(body));
}
function at(node, pointer) { // RFC 6901; undefined when absent
  for (const part of pointer.split('/').slice(1)) {
    const k = part.replace(/~1/g, '/').replace(/~0/g, '~');
    if (node && node.t === 'obj') node = node.v.get(k);
    else if (node && node.t === 'arr' && /^(0|[1-9][0-9]*)$/.test(k)) node = node.v[Number(k)];
    else return undefined;
  }
  return node;
}
// Missing, null, booleans, numbers, strings, in that order (kasumi-query scalar.rs).
const rank = (n) => (n === undefined ? 0 : { null: 1, bool: 2, num: 3, str: 4, arr: 5, obj: 5 }[n.t]);
function order(a, b) {
  if (rank(a) !== rank(b)) return rank(a) - rank(b);
  if (rank(a) < 2) return 0;
  if (a.t === 'str') return byBytes(a.v, b.v);
  return a.v < b.v ? -1 : a.v > b.v ? 1 : 0;
}
const equal = (a, b) => a !== undefined && a.t === b.t && (a.t === 'num' ? order(a, b) === 0 : canonical(a) === canonical(b));
function holds(op, a, v) {
  const range = (f) => a !== undefined && a.t === v.t && rank(a) >= 2 && rank(a) <= 4 && f(order(a, v));
  switch (op) {
    case 'eq': return equal(a, v);
    case 'ne': return !equal(a, v);
    case 'gt': return range((o) => o > 0);
    case 'gte': return range((o) => o >= 0);
    case 'lt': return range((o) => o < 0);
    case 'lte': return range((o) => o <= 0);
    case 'in': return v.v.some((x) => equal(a, x));
    case 'nin': return !v.v.some((x) => equal(a, x));
    case 'exists': return (a !== undefined) === v.v;
    default: return a !== undefined && a.t === 'arr' && a.v.some((x) => equal(x, v));
  }
}
const UNSUPPORTED = ['search', 'select', 'group_by', 'aggregate', 'paging'];
function parseQuery(n) {
  const f = members(n, 'query', ['collection'], ['filter', 'sort', 'limit', 'cursor', 'allow_scan'].concat(UNSUPPORTED));
  for (const k of UNSUPPORTED) if (f(k)) refuse('INVALID_ARGUMENT', 'the peer does not implement `' + k + '`');
  const q = { collection: name(f('collection'), 'collection'), filter: f('filter') ? parseFilter(f('filter')) : () => true, sort: [], limit: 100, cursor: null };
  for (const s of f('sort') ? list(f('sort'), 'sort') : []) {
    const k = str(s, 'sort key'), down = k.startsWith('-');
    if (!k.slice(down ? 1 : 0).startsWith('/')) invalid('invalid sort key ' + k);
    q.sort.push([k.slice(down ? 1 : 0), down ? -1 : 1]);
  }
  if (f('limit') && f('limit').t !== 'null') q.limit = Number(u64(f('limit'), 'limit'));
  if (q.limit < 1) invalid('limit must be at least 1');
  if (f('cursor') && f('cursor').t !== 'null') q.cursor = str(f('cursor'), 'cursor');
  // A cursor continues the identical query: everything but the cursor itself.
  q.identity = canonical({ t: 'obj', v: new Map([...n.v].filter(([k]) => k !== 'cursor')) });
  return q;
}

// ---- protobuf and gRPC frames
function varint(n) {
  const out = [];
  let v = BigInt(n);
  while (v >= 128n) { out.push(Number((v & 127n) | 128n)); v >>= 7n; }
  out.push(Number(v));
  return Buffer.from(out);
}
const bytesField = (num, b) => { const x = Buffer.from(b); return Buffer.concat([varint((num << 3) | 2), varint(x.length), x]); };
const intField = (num, v) => (BigInt(v) === 0n ? Buffer.alloc(0) : Buffer.concat([varint(num << 3), varint(v)]));
const message = (...parts) => Buffer.concat(parts);
// The only field these requests have: number 1, length-delimited, exactly once or absent.
function onlyField(buf) {
  if (buf.length === 0) return buf;
  let i = 1, len = 0, scale = 1;
  if (buf[0] !== 10) invalid('protobuf: expected field 1');
  for (;;) {
    if (i >= buf.length) invalid('protobuf: truncated');
    const b = buf[i++];
    len += (b & 127) * scale;
    scale *= 128;
    if (b < 128) break;
  }
  if (i + len !== buf.length) invalid('protobuf: more than field 1');
  return buf.subarray(i);
}

const pathPart = (s) => s.replace(/~/g, '~0').replace(/\//g, '~1');
const target = (o) => '/' + pathPart(o.collection) + '/' + pathPart(o.id);
const sha256 = (s) => crypto.createHash('sha256').update(s).digest('hex');

class Peer {
  constructor(o) { this.o = o; this.reset(); }

  reset() {
    this.revision = 1n;
    this.collections = new Map(); // name -> { epoch, docs: Map id -> { version, body } }
    this.receipts = new Map();    // idempotency key -> { digest, revision, paths } | { digest, code }
    this.cursors = new Map();     // token -> { identity, rows, offset, revision, policy }
    this.faults = {};
    this.interfering = new Map(); // "coll\0id" -> { left, body }
    this.stats = { calls: {}, faults: {}, applied: 0, rejected: {}, replayed: 0, interfered: 0, bad_auth: 0, refused: [], noncanonical: 0,
      untimed: {}, last_read_set: null, last_targets: null };
  }

  collection(n) {
    if (this.o.collections && !this.o.collections.has(n)) refuse('NOT_FOUND', 'collection not found');
    if (!this.collections.has(n)) this.collections.set(n, { epoch: 1n, docs: new Map() });
    return this.collections.get(n);
  }

  store(collection, id, body) {
    this.revision += 1n;
    const c = this.collection(collection);
    c.docs.set(id, { version: this.revision, body });
    c.epoch = this.revision;
    return this.revision;
  }

  fault(rpc) {
    const mode = (this.faults[rpc] || []).shift() || null;
    if (mode) this.stats.faults[rpc] = (this.stats.faults[rpc] || 0) + 1;
    return mode;
  }

  // Each RPC takes the request's field 1 and a fault mode, and returns the reply message.
  ReadSnapshot(req, mode) {
    const f = members(parseJson(req), 'snapshot request', ['documents', 'queries', 'time_bounds']);
    if (f('time_bounds').t !== 'null') invalid('the peer does not implement time_bounds');
    const queries = list(f('queries'), 'queries').map(parseQuery);
    const revision = mode === 'newer' ? this.revision - 1n : this.revision;
    const documents = list(f('documents'), 'documents').map((n) => {
      const g = members(n, 'document key', ['collection', 'id']);
      const collection = name(g('collection'), 'collection');
      let id = name(g('id'), 'id');
      const d = this.collection(collection).docs.get(id);
      if (mode === 'otherkey') id += 'x';
      const document = d ? '{"id":' + quote(id) + ',"version":' + (mode === 'v0' ? 0 : mode === 'newer' ? revision + 1n : d.version) + ',"body":' + canonical(d.body) + '}' : 'null';
      return '{"key":{"collection":' + quote(collection) + ',"id":' + quote(id) + '},"document":' + document + '}';
    });
    const epochs = new Map();
    const answers = queries.map((q) => {
      if (q.cursor) invalid('snapshot queries take no cursor');
      const rows = this.rows(q);
      if (rows.length > q.limit) refuse('RESOURCE_EXHAUSTED', 'snapshot query matches more rows than its limit or max_result_bytes allows');
      epochs.set(q.collection, this.collection(q.collection).epoch);
      return '{"revision":' + revision + ',"rows":[' + rows.map((r) => '{"id":' + quote(r.id) + ',"version":' + r.version + ',"body":' + canonical(r.body) + ',"score":null}').join(',') + '],"aggregates":[],"cursor":null}';
    });
    const incarnation = mode === 'otherinc' ? this.o.incarnation.slice(0, -1) + (this.o.incarnation.endsWith('0') ? '1' : '0') : this.o.incarnation;
    // Only a queried collection has an epoch here: a point read fences its document alone.
    const epochText = [...epochs.keys()].sort(byBytes).map((k) => quote(k) + ':' + epochs.get(k)).join(',');
    return bytesField(1, '{"revision":' + revision + ',"incarnation":' + quote(incarnation) + ',"policy_epoch":' + this.o.policy + ',"schema_epoch":' + this.o.schema +
      ',"collection_epochs":{' + epochText + '},"trusted_leader_time_ms":null,"documents":[' + documents.join(',') + '],"queries":[' + answers.join(',') + ']' +
      (mode === 'extra' ? ',"extra":1' : '') + '}');
  }

  Mutate(req, mode) {
    const batch = parseBatch(req);
    if (batch.text !== req.toString()) this.stats.noncanonical++;
    // Refused before the key is looked at: nothing is retained (mutation_apply.rs:170).
    name({ t: 'str', v: batch.key }, 'idempotency_key');
    if (batch.ops.length < 1 || batch.ops.length > 256) invalid('invalid mutation operation count');
    for (const o of batch.ops) { name({ t: 'str', v: o.collection }, 'collection'); name({ t: 'str', v: o.id }, 'id'); }
    const digest = sha256(batch.text);
    const kept = this.receipts.get(batch.key);
    if (kept) {
      // Exact replay returns the retained outcome, a rejection too; other input is a conflict
      // that leaves it alone (mutation_apply.rs:209).
      if (kept.digest !== digest) refuse('CONFLICT', 'idempotency key reused for different input');
      this.stats.replayed++;
      if (kept.code) refuse(kept.code, 'retained rejection');
      return this.receipt(kept);
    }
    if (mode === 'lostnone') refuse('UNAVAILABLE', 'fault');
    this.stats.last_read_set = batch.readSet.map((a) => JSON.parse(a.node.raw));
    this.stats.last_targets = batch.ops.map(target);
    for (const o of batch.ops) {
      const k = o.collection + '\0' + o.id, w = this.interfering.get(k);
      if (!w || w.left === 0) continue;
      w.left--;
      this.stats.interfered++;
      const d = this.collection(o.collection).docs.get(o.id);
      this.store(o.collection, o.id, w.body || (d ? d.body : parseJson(Buffer.from('{}'))));
    }
    try {
      if (mode === 'conflict') refuse('CONFLICT', 'fault');
      if (mode === 'sealed') refuse('SEALED', 'fault');
      this.assertions(batch.readSet);
      this.apply(batch.ops);
    } catch (e) {
      if (!(e instanceof Refused)) throw e;
      // A rejection takes a revision and is retained (mutation_apply.rs:356).
      this.revision += 1n;
      this.receipts.set(batch.key, { digest, code: e.code });
      this.stats.rejected[e.code] = (this.stats.rejected[e.code] || 0) + 1;
      throw e;
    }
    const done = { digest, revision: this.revision, paths: batch.ops.map(target).sort(byBytes) };
    this.receipts.set(batch.key, done);
    this.stats.applied++;
    if (mode === 'lost') refuse('UNAVAILABLE', 'fault');
    return this.receipt(mode === 'badreceipt' ? Object.assign({}, done, { paths: ['/other/document'] }) : done);
  }

  assertions(readSet) { // state.rs `validate_read_assertions`
    const seen = new Set(), now = BigInt(Date.now());
    for (const a of readSet) {
      if (a.kind === 'before' && now > a.at) refuse('CONFLICT', 'transaction authorization deadline expired');
      if (a.kind === 'not_before' && now < a.at) refuse('CONFLICT', 'transaction authorization not started');
      if (a.kind === 'snapshot' && (a.incarnation !== this.o.incarnation || a.policy !== BigInt(this.o.policy) || a.schema !== BigInt(this.o.schema))) {
        refuse('CONFLICT', 'snapshot identity or authority changed');
      }
      if (a.kind === 'document' && !this.expected(this.collection(a.collection).docs.get(a.id), a.expected)) refuse('CONFLICT', 'read document precondition failed');
      if (a.kind === 'collection' && this.collection(a.collection).epoch !== a.epoch) refuse('CONFLICT', 'read collection changed');
      const identity = JSON.stringify([a.kind, a.collection || '', a.id || '']);
      if (seen.has(identity)) invalid('duplicate read assertion');
      seen.add(identity);
    }
  }

  expected(d, e) { return e === 'any' || (e === 'absent' ? !d : !!d && d.version === e); }

  apply(ops) { // state.rs `apply_mutations`: all of the batch or none of it
    const seen = new Set(), writes = [];
    for (const o of ops) {
      if (seen.has(target(o))) invalid('duplicate batch target');
      seen.add(target(o));
      const d = this.collection(o.collection).docs.get(o.id);
      if (!this.expected(d, o.expected)) refuse('CONFLICT', 'document precondition failed');
      if (o.op === 'patch' && !d) refuse('NOT_FOUND', 'patch requires an existing document; use put to create it');
      writes.push([o, o.op === 'patch' ? merge(d.body, o.body) : o.body]);
    }
    this.revision += 1n;
    for (const [o, body] of writes) {
      const c = this.collection(o.collection);
      if (o.op !== 'delete') c.docs.set(o.id, { version: this.revision, body });
      else if (!c.docs.delete(o.id)) continue;
      c.epoch = this.revision;
    }
  }

  receipt(r) {
    return message(intField(1, r.revision), bytesField(2, CONTRACT), ...r.paths.map((p) => bytesField(3, message(bytesField(1, p), intField(2, r.revision)))));
  }

  Receipt(req, mode) {
    const r = this.receipts.get(name({ t: 'str', v: req.toString() }, 'idempotency_key'));
    if (!r || mode === 'none') return Buffer.alloc(0);
    const tenant = mode === 'otherscope' ? this.o.tenant + 'x' : this.o.tenant;
    const scope = message(bytesField(1, tenant), bytesField(2, this.o.incarnation), bytesField(3, this.o.principal));
    const outcome = r.code ? bytesField(2, message(bytesField(1, r.code), bytesField(2, 'retained rejection'))) : bytesField(1, this.receipt(r));
    return message(outcome, bytesField(3, mode === 'otherdigest' ? sha256(r.digest) : r.digest), bytesField(4, scope));
  }

  rows(q) {
    const rows = [];
    for (const [id, d] of this.collection(q.collection).docs) if (q.filter(d.body)) rows.push({ id, version: d.version, body: d.body });
    const keys = new Map(rows.map((r) => [r, q.sort.map(([p]) => at(r.body, p))]));
    return rows.sort((a, b) => {
      for (let i = 0; i < q.sort.length; i++) {
        const o = order(keys.get(a)[i], keys.get(b)[i]) * q.sort[i][1];
        if (o) return o;
      }
      return byBytes(a.id, b.id);
    });
  }

  Query(req, mode) {
    const q = parseQuery(parseJson(req));
    let from;
    if (q.cursor) {
      // Every page reads the first page's snapshot, revision included (service.rs:3612).
      from = this.cursors.get(q.cursor);
      this.cursors.delete(q.cursor);
      if (!from || from.identity !== q.identity) refuse('CURSOR_EXPIRED', 'cursor expired or its access policy changed');
    } else from = { identity: q.identity, rows: this.rows(q), offset: 0, revision: this.revision };
    const page = mode === 'emptycursor' ? [] : from.rows.slice(from.offset, from.offset + q.limit);
    const rows = mode === 'duprow' && page.length ? page.concat(page[0]) : page;
    const parts = [intField(1, from.revision)];
    for (const r of rows) {
      const body = mode === 'badbody' ? '{"schema":1}' : canonical(r.body);
      parts.push(bytesField(2, bytesField(1, message(bytesField(1, r.id), intField(2, r.version), bytesField(3, body)))));
    }
    if (mode === 'repeatcursor' || mode === 'emptycursor') parts.push(bytesField(4, q.cursor || 'fault-cursor'));
    else if (from.offset + q.limit < from.rows.length) {
      const token = crypto.randomUUID();
      this.cursors.set(token, Object.assign({}, from, { offset: from.offset + q.limit }));
      parts.push(bytesField(4, token));
    }
    return message(...parts);
  }
}

function merge(old, patch) { // RFC 7396
  if (patch.t !== 'obj') return patch;
  const v = old && old.t === 'obj' ? new Map(old.v) : new Map();
  for (const [k, p] of patch.v) {
    if (p.t === 'null') v.delete(k);
    else v.set(k, merge(v.get(k), p));
  }
  return { t: 'obj', v };
}

const RPCS = ['ReadSnapshot', 'Mutate', 'Receipt', 'Query'];

function answer(stream, body) {
  if (stream.destroyed) return;
  const f = Buffer.alloc(5 + body.length);
  f.writeUInt32BE(body.length, 1);
  body.copy(f, 5);
  stream.respond({ ':status': 200, 'content-type': 'application/grpc' }, { waitForTrailers: true });
  stream.on('wantTrailers', () => stream.sendTrailers({ 'grpc-status': '0' }));
  stream.end(f);
}
function status(stream, grpc, code, text) {
  if (stream.destroyed) return;
  const h = { ':status': 200, 'content-type': 'application/grpc', 'grpc-status': String(grpc), 'grpc-message': encodeURIComponent(text) };
  if (code) h['grpc-status-details-bin'] = Buffer.from(JSON.stringify({ code, message: text })).toString('base64').replace(/=+$/, '');
  stream.respond(h, { endStream: true });
}

function serve(peer, stream, headers, body) {
  const rpc = (headers[':path'] || '').replace('/kasumi.v1.KasumiData/', '');
  if (headers.authorization !== 'Bearer ' + peer.o.token) {
    peer.stats.bad_auth++;
    return status(stream, 16, 'UNAUTHORIZED', 'unknown credential');
  }
  peer.stats.calls[rpc] = (peer.stats.calls[rpc] || 0) + 1;
  if (!headers['grpc-timeout']) peer.stats.untimed[rpc] = (peer.stats.untimed[rpc] || 0) + 1;
  if (!RPCS.includes(rpc)) return status(stream, 12, null, 'the peer does not implement ' + rpc);
  const mode = peer.fault(rpc);
  if (mode === 'stall') return undefined;
  if (mode === 'drop') return stream.session.destroy();
  if (mode === 'capacity') return status(stream, 8, 'RESOURCE_EXHAUSTED', 'fault');
  if (mode === 'audit') return status(stream, 14, 'AUDIT_UNAVAILABLE', 'fault');
  if (mode && mode.startsWith('status:')) {
    const [, grpc, code] = mode.split(':');
    return status(stream, Number(grpc), code === '-' ? null : code, 'fault');
  }
  try {
    if (body.length < 5 || body[0] !== 0 || body.readUInt32BE(1) !== body.length - 5) invalid('gRPC frame');
    const req = onlyField(body.subarray(5));
    const reply = peer[rpc](req, mode);
    if (peer.o.log && rpc !== 'Receipt') console.log('REPLY ' + rpc + ' ' + req.toString('base64') + ' ' + reply.toString('base64'));
    return answer(stream, reply);
  } catch (e) {
    if (!(e instanceof Refused)) throw e;
    if (e.code === 'INVALID_ARGUMENT' && peer.stats.refused.length < 50) peer.stats.refused.push(rpc + ': ' + e.message);
    return status(stream, GRPC[e.code] || 2, e.code, e.message);
  }
}

function command(peer, line) {
  const w = line.split(' ');
  const body = (b64) => parseJson(Buffer.from(b64, 'base64'));
  switch (w[0]) {
    case 'reset': peer.reset(); return 'RESET';
    case 'put': return 'PUT ' + peer.store(w[1], w[2], body(w[3]));
    case 'puts': {
      const pairs = body(w[2]).v;
      for (const p of pairs) peer.store(w[1], p.v[0].v, p.v[1]);
      return 'PUTS ' + pairs.length;
    }
    case 'doc': {
      const d = peer.collection(w[1]).docs.get(w[2]);
      return d ? 'DOC ' + d.version + ' ' + canonical(d.body) : 'DOC none';
    }
    case 'interfere': peer.interfering.set(w[1] + '\0' + w[2], { left: Number(w[3]), body: w[4] ? body(w[4]) : null }); return 'OK';
    case 'fault':
      if (!RPCS.includes(w[1])) return 'ERROR no RPC ' + w[1];
      peer.faults[w[1]] = (peer.faults[w[1]] || []).concat(Array(w[3] ? Number(w[3]) : 1).fill(w[2]));
      return 'FAULT';
    case 'token': peer.o.token = w[1]; return 'TOKEN';
    case 'stats': return 'STATS ' + JSON.stringify(peer.stats);
    case 'quit': process.exit(0);
    default: return 'ERROR unknown command ' + w[0];
  }
}

function main() {
  const dir = process.argv[2];
  const peer = new Peer(options(process.argv.slice(3)));
  const pem = (f) => fs.readFileSync(path.join(dir, f));
  const server = http2.createSecureServer({
    key: pem('server.key'), cert: pem('server.pem'), ca: pem('ca.pem'),
    requestCert: true, rejectUnauthorized: true, minVersion: 'TLSv1.3', allowHTTP1: false,
  });
  server.on('session', (s) => s.on('error', () => {}));
  server.on('stream', (stream, headers) => {
    const chunks = [];
    stream.on('error', () => {});
    stream.on('data', (c) => chunks.push(c));
    stream.on('end', () => serve(peer, stream, headers, Buffer.concat(chunks)));
  });
  server.listen(0, '127.0.0.1', () => console.log('PORT ' + server.address().port));
  readline.createInterface({ input: process.stdin }).on('line', (line) => {
    let out;
    try { out = command(peer, line); } catch (e) { out = 'ERROR ' + e.message; }
    console.log(out);
  }).on('close', () => process.exit(0));
}
main();
