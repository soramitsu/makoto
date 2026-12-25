// Tests of peer.js itself, through its real port: a Node http2 client with the throwaway
// identity asks, and each answer is compared with what the Kasumi source says.
//
//   node peer_test.js PKI_DIR
'use strict';
const http2 = require('http2');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const readline = require('readline');
const { spawn } = require('child_process');

const dir = process.argv[2];
const pem = (f) => fs.readFileSync(path.join(dir, f));
const INC = '00000000-0000-0000-0000-000000000002';
const sha = (s) => crypto.createHash('sha256').update(s).digest('hex');
const b64 = (v) => Buffer.from(typeof v === 'string' ? v : JSON.stringify(v)).toString('base64');
let passed = 0;
const failed = [];
function check(name, got, want) {
  const g = JSON.stringify(got), w = JSON.stringify(want);
  if (g === w) { passed++; console.log('PASS ' + name); } else { failed.push(name); console.log('FAIL ' + name + '\n  got  ' + g + '\n  want ' + w); }
}

function start(...args) {
  const p = spawn(process.execPath, [path.join(__dirname, 'peer.js'), dir, ...args], { stdio: ['pipe', 'pipe', 'inherit'] });
  const waiting = [], lines = [];
  readline.createInterface({ input: p.stdout }).on('line', (l) => { if (waiting.length) waiting.shift()(l); else lines.push(l); });
  const line = () => new Promise((r) => { if (lines.length) r(lines.shift()); else waiting.push(r); });
  return { p, line, tell: (s) => { p.stdin.write(s + '\n'); return line(); } };
}
function parse(buf) { // [[field, number or Buffer], ...]
  const out = [];
  let i = 0;
  const varint = () => { let v = 0, m = 1; for (;;) { const b = buf[i++]; v += (b & 127) * m; m *= 128; if (b < 128) return v; } };
  while (i < buf.length) {
    const k = varint();
    if (k % 8 === 0) out.push([k >> 3, varint()]);
    else { const n = varint(); out.push([k >> 3, buf.subarray(i, i + n)]); i += n; }
  }
  return out;
}
const all = (buf, n) => parse(buf).filter(([k]) => k === n).map(([, v]) => v);
const one = (buf, n) => all(buf, n)[0];
const text = (b) => (b === undefined ? null : b.toString());

async function main() {
  const peer = start('--token', 'tok');
  const port = (await peer.line()).split(' ')[1];
  const tls = { ca: pem('ca.pem'), cert: pem('client.pem'), key: pem('client.key') };
  let session = null;
  function call(rpc, request, headers = {}) {
    if (!session || session.destroyed || session.closed) { session = http2.connect('https://127.0.0.1:' + port, tls); session.on('error', () => {}); }
    const r = Buffer.from(request), size = [];
    for (let n = r.length; ; n = Math.floor(n / 128)) { size.push(n > 127 ? (n % 128) | 128 : n); if (n < 128) break; }
    const message = r.length ? Buffer.concat([Buffer.from([10, ...size]), r]) : r;
    const frame = Buffer.concat([Buffer.from([0, 0, 0, 0, 0]), message]);
    frame.writeUInt32BE(message.length, 1);
    return new Promise((resolve) => {
      const s = session.request(Object.assign({ ':method': 'POST', ':path': '/kasumi.v1.KasumiData/' + rpc, 'content-type': 'application/grpc', te: 'trailers', authorization: 'Bearer tok', 'grpc-timeout': '5S' }, headers));
      const chunks = [];
      let h = {};
      s.on('response', (x) => { h = x; });
      s.on('trailers', (t) => { h = Object.assign({}, h, t); });
      s.on('data', (c) => chunks.push(c));
      s.on('error', () => resolve({ grpc: -1 }));
      s.on('close', () => {
        const d = h['grpc-status-details-bin'];
        resolve({ grpc: h['grpc-status'] === undefined ? -1 : Number(h['grpc-status']), code: d ? JSON.parse(Buffer.from(d, 'base64')).code : null, body: Buffer.concat(chunks).subarray(5) });
      });
      s.end(frame);
    });
  }
  const refusal = (r) => [r.grpc, r.code];
  const snapshot = async (documents, queries = []) => {
    const r = await call('ReadSnapshot', JSON.stringify({ documents: documents.map(([collection, id]) => ({ collection, id })), queries, time_bounds: null }));
    return r.grpc ? refusal(r) : JSON.parse(text(one(r.body, 1)));
  };
  const put = (id, body, expected) => Object.assign({ op: 'put', collection: 'c', id, body }, expected === undefined ? {} : { expected });
  const batch = (key, operations, readSet) => JSON.stringify(Object.assign({ idempotency_key: key }, readSet ? { read_set: readSet } : {}, { operations }));
  const mutate = async (b) => {
    const r = await call('Mutate', b);
    return r.grpc ? refusal(r) : { revision: one(r.body, 1), contract: text(one(r.body, 2)), versions: all(r.body, 3).map((v) => [text(one(v, 1)), one(v, 2)]) };
  };
  const receipt = async (key) => {
    const r = await call('Receipt', key);
    if (r.grpc) return refusal(r);
    if (r.body.length === 0) return null;
    const committed = one(r.body, 1), rejected = one(r.body, 2);
    return { committed: committed ? one(committed, 1) : null, rejected: rejected ? text(one(rejected, 1)) : null, digest: text(one(r.body, 3)), scope: parse(one(r.body, 4)).map(([, v]) => text(v)) };
  };
  const query = async (q) => {
    const r = await call('Query', JSON.stringify(q));
    return r.grpc ? refusal(r) : { revision: one(r.body, 1), ids: all(r.body, 2).map((x) => text(one(one(x, 1), 1))), cursor: text(one(r.body, 4)) };
  };
  const stats = async () => JSON.parse((await peer.tell('stats')).slice(6));

  // Point reads.
  check('put command', await peer.tell('put c a ' + b64('{ "n": 12345678901234567890.10, "b": 1 }')), 'PUT 2');
  check('a point read', await snapshot([['c', 'a'], ['c', 'none']]), { revision: 2, incarnation: INC, policy_epoch: 1, schema_epoch: 1, collection_epochs: {}, trusted_leader_time_ms: null,
    documents: [{ key: { collection: 'c', id: 'a' }, document: { id: 'a', version: 2, body: { b: 1, n: 12345678901234567890.10 } } }, { key: { collection: 'c', id: 'none' }, document: null }], queries: [] });
  check('a number keeps its digits, members are sorted', await peer.tell('doc c a'), 'DOC 2 {"b":1,"n":12345678901234567890.10}');
  check('unknown field refused', refusal(await call('ReadSnapshot', '{"documents":[],"queries":[],"time_bounds":null,"x":1}')), [3, 'INVALID_ARGUMENT']);
  check('missing time_bounds refused', refusal(await call('ReadSnapshot', '{"documents":[],"queries":[]}')), [3, 'INVALID_ARGUMENT']);
  check('a member twice refused', refusal(await call('ReadSnapshot', '{"documents":[],"documents":[],"queries":[],"time_bounds":null}')), [3, 'INVALID_ARGUMENT']);
  check('empty name refused', await snapshot([['c', '']]), [3, 'INVALID_ARGUMENT']);
  for (const [mode, f, want] of [['otherkey', (s) => s.documents[0].key.id, 'ax'], ['v0', (s) => s.documents[0].document.version, 0], ['newer', (s) => s.documents[0].document.version - s.revision, 1],
    ['otherinc', (s) => s.incarnation === INC, false], ['extra', (s) => s.extra, 1]]) {
    await peer.tell('fault ReadSnapshot ' + mode);
    check('snapshot fault ' + mode, f(await snapshot([['c', 'a']])), want);
  }
  check('a fault is used once', (await snapshot([['c', 'a']])).documents[0].document.version, 2);

  // Writes, preconditions and receipts.
  await peer.tell('reset');
  const first = batch('k1', [put('b', { z: 1 }, 'absent'), { op: 'put', collection: 'c/1~', id: 'a/~', body: 2 }]);
  check('a batch and its receipt', await mutate(first), { revision: 2, contract: 'kasumi.write-receipt.v1', versions: [['/c/b', 2], ['/c~11~0/a~1~0', 2]] });
  check('the same batch again is replayed', await mutate(first), { revision: 2, contract: 'kasumi.write-receipt.v1', versions: [['/c/b', 2], ['/c~11~0/a~1~0', 2]] });
  check('the retained receipt', await receipt('k1'), { committed: 2, rejected: null, digest: sha(first), scope: ['t', INC, 'p'] });
  check('another batch with that key', await mutate(batch('k1', [put('b', { z: 2 })])), [10, 'CONFLICT']);
  check('  leaves the receipt', (await receipt('k1')).committed, 2);
  check('  and the document', await peer.tell('doc c b'), 'DOC 2 {"z":1}');
  const stale = batch('k2', [put('b', 1, 'absent')]);
  check('absent expected, present', await mutate(stale), [10, 'CONFLICT']);
  check('the rejection is retained', await receipt('k2'), { committed: null, rejected: 'CONFLICT', digest: sha(stale), scope: ['t', INC, 'p'] });
  check('and is what a resend gets', await mutate(stale), [10, 'CONFLICT']);
  check('a rejection takes a revision', (await snapshot([['c', 'b']])).revision, 3);
  check('no receipt', await receipt('never'), null);
  check('version expected, wrong', await mutate(batch('k3', [put('b', 1, { version: 9 })])), [10, 'CONFLICT']);
  check('version expected, right', (await mutate(batch('k4', [put('b', 1, { version: 2 })]))).revision, 5);
  check('all or nothing', await mutate(batch('k5', [put('new', 1), put('b', 1, 'absent')])), [10, 'CONFLICT']);
  check('  nothing written', await peer.tell('doc c new'), 'DOC none');
  check('one target twice', await mutate(batch('k6', [put('x', 1), put('x', 2)])), [3, 'INVALID_ARGUMENT']);
  check('  is retained too', (await receipt('k6')).rejected, 'INVALID_ARGUMENT');
  check('no operation', await mutate(batch('k7', [])), [3, 'INVALID_ARGUMENT']);
  check('  is not', await receipt('k7'), null);
  check('patch', (await mutate(batch('k8', [put('p', { a: { x: 1, y: 2 }, b: 1 })]))).revision > 0 && (await mutate(batch('k9', [{ op: 'patch', collection: 'c', id: 'p', patch: { a: { x: null, z: 3 }, b: null } }]))).revision > 0 && (await peer.tell('doc c p')).replace(/^DOC \d+ /, ''), '{"a":{"y":2,"z":3}}');
  check('patch of an absent document', await mutate(batch('k10', [{ op: 'patch', collection: 'c', id: 'nope', patch: {} }])), [5, 'NOT_FOUND']);
  check('delete', (await mutate(batch('k11', [{ op: 'delete', collection: 'c', id: 'p' }]))).versions.length === 1 && await peer.tell('doc c p'), 'DOC none');

  // Read sets.
  await peer.tell('reset');
  await peer.tell('put c a ' + b64('1'));
  const snap = { kind: 'snapshot', incarnation: INC, policy_epoch: 1, schema_epoch: 1 };
  const docA = (expected) => ({ kind: 'document', collection: 'c', id: 'a', expected });
  check('read set holds', (await mutate(batch('r1', [put('w', 1)], [snap, docA({ version: 2 }), { kind: 'document', collection: 'c', id: 'q', expected: 'absent' }]))).revision, 3);
  check('another incarnation', await mutate(batch('r2', [put('w', 1)], [Object.assign({}, snap, { incarnation: 'x' })])), [10, 'CONFLICT']);
  check('another policy epoch', await mutate(batch('r3', [put('w', 1)], [Object.assign({}, snap, { policy_epoch: 2 })])), [10, 'CONFLICT']);
  check('document changed', await mutate(batch('r4', [put('w', 1)], [docA({ version: 1 })])), [10, 'CONFLICT']);
  check('assertion twice', await mutate(batch('r5', [put('w', 1)], [snap, snap])), [3, 'INVALID_ARGUMENT']);
  check('unknown assertion', await mutate(batch('r6', [put('w', 1)], [{ kind: 'other' }])), [3, 'INVALID_ARGUMENT']);
  const q = { collection: 'c' };
  const seen = await snapshot([], [q]);
  check('a queried collection gives its epoch', [Object.keys(seen.collection_epochs), seen.queries[0].rows.map((r) => r.id)], [['c'], ['a', 'w']]);
  const fence = [{ kind: 'collection', collection: 'c', data_epoch: seen.collection_epochs.c }];
  check('collection epoch holds', typeof (await mutate(batch('r7', [put('v', 1)], fence))).revision, 'number');
  check('collection changed', await mutate(batch('r8', [put('u', 1)], fence)), [10, 'CONFLICT']);
  check('deadline passed', await mutate(batch('r9', [put('u', 1)], [{ kind: 'before', not_after_ms: 1 }])), [10, 'CONFLICT']);
  check('not before', await mutate(batch('r10', [put('u', 1)], [{ kind: 'not_before', not_before_ms: 9e15 }])), [10, 'CONFLICT']);
  check('interfere command', await peer.tell('interfere c a 1 ' + b64('"other"')), 'OK');
  check('a competing writer', await mutate(batch('r11', [put('a', 5, { version: 2 })], [docA({ version: 2 })])), [10, 'CONFLICT']);
  check('  its value stays', (await peer.tell('doc c a')).split(' ')[2], '"other"');

  // Lost answers.
  await peer.tell('reset');
  await peer.tell('fault Mutate lost');
  const lost = batch('l1', [put('a', 1)]);
  check('lost: unavailable', await mutate(lost), [14, 'UNAVAILABLE']);
  check('lost: committed all the same', (await receipt('l1')).committed, 2);
  await peer.tell('fault Mutate lostnone');
  check('lostnone', [await mutate(batch('l2', [put('a', 2)])), await receipt('l2'), await peer.tell('doc c a')], [[14, 'UNAVAILABLE'], null, 'DOC 2 1']);
  await peer.tell('fault Mutate sealed');
  check('sealed', [await mutate(batch('l3', [put('a', 2)])), (await receipt('l3')).rejected], [[9, 'SEALED'], 'SEALED']);
  await peer.tell('fault Mutate badreceipt');
  check('badreceipt', (await mutate(batch('l4', [put('a', 2)]))).versions[0][0], '/other/document');
  for (const mode of ['none', 'otherdigest', 'otherscope']) {
    await peer.tell('fault Receipt ' + mode);
    const r = await receipt('l1');
    check('receipt fault ' + mode, r === null ? 'none' : r.digest !== sha(lost) ? 'otherdigest' : r.scope[0] !== 't' ? 'otherscope' : 'as kept', mode);
  }

  // A batch whose text is not serde_json's: the digest Kasumi keeps is not that of the text.
  const spaced = '{"operations":[{"op":"put","collection":"c","id":"s","body":{"b":1,"a":2},"expected":"any"}],"idempotency_key":"n1"}';
  await mutate(spaced);
  check('digest of the typed batch', (await receipt('n1')).digest, sha('{"idempotency_key":"n1","operations":[{"op":"put","collection":"c","id":"s","body":{"a":2,"b":1}}]}'));
  check('noncanonical counted once', (await stats()).noncanonical, 1);

  // Queries.
  await peer.tell('reset');
  await peer.tell('puts c ' + b64([['r4', { s: 'open', n: 2, t: ['x'] }], ['r2', { s: 'open', n: 10 }], ['r3', { s: 'shut', n: 1 }], ['r1', { s: 'open', n: 2 }], ['r5', { s: 'open' }]]));
  const ids = async (filter, sort) => (await query(Object.assign({ collection: 'c' }, filter ? { filter } : {}, sort ? { sort } : {}))).ids;
  check('equality and order by number, ties by id', await ids({ '/s': 'open' }, ['/n']), ['r5', 'r1', 'r4', 'r2']);
  check('descending', await ids({ '/s': 'open' }, ['-/n']), ['r2', 'r1', 'r4', 'r5']);
  check('range skips the absent', await ids({ '/n': { gte: 2, lt: 10 } }), ['r1', 'r4']);
  check('ne matches the absent', await ids({ '/n': { ne: 2 } }), ['r2', 'r3', 'r5']);
  check('in, nin', [await ids({ '/n': { in: [1, 10] } }), await ids({ '/n': { nin: [1, 10] } })], [['r2', 'r3'], ['r1', 'r4', 'r5']]);
  check('exists, contains', [await ids({ '/n': { exists: false } }), await ids({ '/t': { contains: 'x' } })], [['r5'], ['r4']]);
  check('and, or, not', await ids({ or: [{ '/n': 1 }, { and: [{ '/n': 10 }, { not: { '/s': 'shut' } }] }] }), ['r2', 'r3']);
  const page1 = await query({ collection: 'c', sort: ['/n'], limit: 2 });
  await peer.tell('put c r0 ' + b64({ n: 0 }));
  const page2 = await query({ collection: 'c', sort: ['/n'], limit: 2, cursor: page1.cursor });
  const page3 = await query({ collection: 'c', sort: ['/n'], limit: 2, cursor: page2.cursor });
  check('pages read the first page\'s snapshot', [page1.ids, page2.ids, page3.ids, page3.cursor, page1.revision, page3.revision], [['r5', 'r3'], ['r1', 'r4'], ['r2'], null, 6, 6]);
  check('a used cursor', await query({ collection: 'c', sort: ['/n'], limit: 2, cursor: page1.cursor }), [9, 'CURSOR_EXPIRED']);
  const again = await query({ collection: 'c', sort: ['/n'], limit: 2 });
  check('a cursor of another query', await query({ collection: 'c', sort: ['/n'], limit: 3, cursor: again.cursor }), [9, 'CURSOR_EXPIRED']);
  check('what is not implemented is refused', await query({ collection: 'c', select: ['/n'] }), [3, 'INVALID_ARGUMENT']);
  check('unknown operator', await query({ collection: 'c', filter: { '/n': { like: 1 } } }), [3, 'INVALID_ARGUMENT']);
  check('a snapshot query over its limit', await snapshot([], [{ collection: 'c', limit: 2 }]), [8, 'RESOURCE_EXHAUSTED']);
  for (const [mode, f, want] of [['duprow', (r) => r.ids, ['r5', 'r0', 'r5']], ['emptycursor', (r) => [r.ids, r.cursor !== null], [[], true]], ['repeatcursor', (r) => r.cursor, 'fault-cursor']]) {
    await peer.tell('fault Query ' + mode);
    check('query fault ' + mode, f(await query({ collection: 'c', sort: ['/n'], limit: 2 })), want);
  }

  // Credentials, transport faults, statistics.
  await peer.tell('fault ReadSnapshot capacity');
  await peer.tell('fault ReadSnapshot audit');
  await peer.tell('fault ReadSnapshot status:12:-');
  check('faults in order', [await snapshot([['c', 'a']]), await snapshot([['c', 'a']]), await snapshot([['c', 'a']])], [[8, 'RESOURCE_EXHAUSTED'], [14, 'AUDIT_UNAVAILABLE'], [12, null]]);
  await peer.tell('fault Receipt drop');
  check('drop', (await call('Receipt', 'x')).grpc, -1);
  check('another bearer', refusal(await call('Receipt', 'x', { authorization: 'Bearer other' })), [16, 'UNAUTHORIZED']);
  await peer.tell('token next');
  check('token command', [refusal(await call('Receipt', 'x')), refusal(await call('Receipt', 'x', { authorization: 'Bearer next' }))], [[16, 'UNAUTHORIZED'], [0, null]]);
  await peer.tell('token tok');
  check('an RPC that is not there', (await call('Collections', '')).grpc, 12);
  const st = await stats();
  check('statistics', [st.bad_auth, st.calls.Collections, st.faults.ReadSnapshot, st.untimed, st.refused.length > 0], [2, 1, 3, {}, true]);
  check('unknown command', await peer.tell('nonsense'), 'ERROR unknown command nonsense');

  // Options.
  const strict = start('--collections', 'c,d', '--incarnation', 'inc-1', '--policy-epoch', '7', '--log');
  const other = (await strict.line()).split(' ')[1];
  const old = session;
  session = http2.connect('https://127.0.0.1:' + other, tls);
  old.close();
  const h = { authorization: 'Bearer peer-token' };
  const ask = async (collection) => {
    const r = await call('ReadSnapshot', JSON.stringify({ documents: [{ collection, id: 'a' }], queries: [], time_bounds: null }), h);
    return r.grpc ? refusal(r) : JSON.parse(text(one(r.body, 1)));
  };
  const s = await ask('c');
  check('options', [s.incarnation, s.policy_epoch, s.schema_epoch], ['inc-1', 7, 1]);
  check('--log prints the answer', (await strict.line()).split(' ').slice(0, 2), ['REPLY', 'ReadSnapshot']);
  check('a collection that was not created', await ask('zz'), [5, 'NOT_FOUND']);
  session.close();
  for (const x of [peer, strict]) x.p.stdin.end();
  console.log(passed + ' passed, ' + failed.length + ' failed');
  process.exit(failed.length ? 1 : 0);
}
main();
