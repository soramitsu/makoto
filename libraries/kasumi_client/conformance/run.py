#!/opt/homebrew/bin/python3.12
"""Conformance run of kasumi_client against a Kasumi-shaped Node gRPC server (loopback).

    run.py DRIVER PKI_DIR [--slow] [--leak CALLS]

DRIVER is the built conformance/client binary; PKI_DIR holds the throwaway PKI made by
../tonic/conformance/make_certs.sh. Each case sends one command to the driver, compares
the answer with the expected one and prints PASS or FAIL; exits 1 when any case fails.
`--slow` adds the 20-second mutation-deadline case. `--leak CALLS` adds a long run of
mixed calls that samples the driver's memory footprint and open
descriptors. Standard library only.
"""
import base64
import ctypes
import hashlib
import json
import os
import queue
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
NODE = '/opt/homebrew/bin/node'
TOKEN = 'conformance-token'
FIELDS = ['kind', 'grpc', 'db', 'sent', 'refused', 'revision', 'count', 'pe', 'se', 'start', 'end', 'ms', 'out']
OK, RPC, INVALID, LOCAL, BUSY, UNKNOWN, CONFLICT, REJECTED = range(8)


class Proc:
    def __init__(self, argv, what):
        self.what = what
        self.p = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        self.q = queue.Queue()
        threading.Thread(target=self.pump, daemon=True).start()

    def pump(self):
        for line in self.p.stdout:
            self.q.put(line.rstrip('\n'))
        self.q.put(None)

    def line(self, timeout):
        try:
            v = self.q.get(timeout=timeout)
        except queue.Empty:
            raise RuntimeError('no line from %s within %d s' % (self.what, timeout))
        if v is None:
            self.q.put(None)
            raise RuntimeError('%s exited (status %s)' % (self.what, self.p.poll()))
        return v

    def send(self, text):
        self.p.stdin.write(text + '\n')
        self.p.stdin.flush()


results = []


def check(name, cond, seen):
    results.append((name, bool(cond)))
    print('%s %-34s %s' % ('PASS' if cond else 'FAIL', name, seen), flush=True)


def ask(drv, cmd, timeout=60):
    drv.send(cmd)
    line = drv.line(timeout)
    if not line.startswith('A '):
        raise RuntimeError('driver said %r to %r' % (line, cmd))
    return dict(zip(FIELDS, (int(x) for x in line[2:].split())))


def short(a):
    return 'kind=%(kind)d grpc=%(grpc)d db=%(db)d sent=%(sent)d rev=%(revision)d count=%(count)d ' \
           'epochs=%(pe)d/%(se)d span=%(start)d..%(end)d %(ms)dms' % a


def expect(drv, name, cmd, timeout=60, **want):
    a = ask(drv, cmd, timeout)
    ms_lo = want.pop('ms_lo', None)
    ms_hi = want.pop('ms_hi', None)
    width = want.pop('width', None)
    ok = all(a[k] in v if isinstance(v, tuple) else a[k] == v for k, v in want.items())
    if ms_lo is not None:
        ok = ok and a['ms'] >= ms_lo
    if ms_hi is not None:
        ok = ok and a['ms'] <= ms_hi
    if width is not None:
        ok = ok and a['end'] - a['start'] == width
    check(name, ok, short(a))
    return a


def cases(drv, srv, slow):
    T = '/a/b,/a/c'
    # ReadSnapshot, one call (kc_rpc) and niue-core's retry rule (kc_state).
    expect(drv, 'snapshot ok', 'S rpc ok 4096', kind=OK, start=2, end=16)
    expect(drv, 'snapshot reply over max_json', 'S rpc big 4096', kind=INVALID, grpc=8, db=0)
    expect(drv, 'snapshot envelope missing', 'S rpc empty 4096', kind=INVALID, grpc=15)
    # Rust `envelope`: a length that does not match the rest is ResourceExhausted.
    expect(drv, 'snapshot envelope trailing', 'S rpc trailing 4096', kind=INVALID, grpc=8, db=0)
    expect(drv, 'snapshot UNAVAILABLE', 'S rpc unavail 4096', kind=RPC, grpc=14, db=12)
    expect(drv, 'snapshot INDEX_REQUIRED', 'S rpc index 4096', kind=RPC, grpc=9, db=10)
    expect(drv, 'snapshot capacity, one call', 'S rpc capforever 4096', kind=RPC, grpc=8, db=9)
    expect(drv, 'state snapshot 2 capacity refusals', 'S state cap2 4096', kind=OK, ms_lo=35, ms_hi=1000)
    expect(drv, 'state snapshot audit capacity', 'S state audit1 4096', kind=OK, ms_lo=10, ms_hi=1000)
    expect(drv, 'state snapshot no retry on 14/12', 'S state unavail 4096', kind=RPC, grpc=14, db=12, ms_hi=1000)
    expect(drv, 'state snapshot INDEX_REQUIRED', 'S state index 4096', kind=RPC, grpc=9, ms_hi=1000)
    # A loop that runs out of time ends with the last refusal, or with DEADLINE_EXCEEDED
    # when the last attempt started just before the deadline (as `timeout_at` does).
    # Either answer is accepted at the deadline; the server's arrival times show that no
    # attempt started after it: all attempts within 5 s of the first, each with a positive
    # grpc-timeout.
    for case, name, want in [('capforever', 'state snapshot capacity to 5 s', dict(kind=RPC, grpc=(8, 4), db=(9, 0))),
                             ('nodetails', 'state snapshot 8 without code', dict(kind=RPC, grpc=(8, 4), db=0)),
                             ('big', 'state snapshot oversize retried', dict(kind=(INVALID, RPC), grpc=(8, 4), db=0))]:
        mark(srv, 'snap:' + case)
        expect(drv, name, 'S state %s 4096' % case, ms_lo=4000, ms_hi=5600, **want)
        a = srv_stats(srv)['arrivals'].get('snap:' + case, {})
        span = a.get('last', 0) - a.get('first', 0)
        check(name + ': no attempt after 5 s', a.get('n', 0) >= 2 and span <= 5000 and a.get('untimed', 1) == 0
              and (a.get('min_timeout_ms') or 0) > 0,
              'attempts=%s span=%d ms smallest grpc-timeout=%s ms' % (a.get('n'), span, a.get('min_timeout_ms')))

    # Query.
    expect(drv, 'query rows', 'Q rpc rows 100', kind=OK, revision=10, count=2)
    expect(drv, 'query rows over limit', 'Q rpc rows 1', kind=INVALID)
    expect(drv, 'query row newer than revision', 'Q rpc future 100', kind=INVALID)
    expect(drv, 'query rows and aggregates', 'Q rpc both 100', kind=INVALID)
    expect(drv, 'query row without id', 'Q rpc noid 100', kind=INVALID)
    expect(drv, 'query aggregates with cursor', 'Q rpc aggcursor 100', kind=INVALID)
    expect(drv, 'query unknown field (strict)', 'Q rpc unknownfield 100', kind=INVALID)
    expect(drv, 'state query limit 0 refused', 'Q state rows 0', kind=INVALID, sent=0)
    expect(drv, 'state query limit 502 refused', 'Q state rows 502', kind=INVALID, sent=0)
    expect(drv, 'state query rows', 'Q state rows 501', kind=OK, revision=10, count=2)

    # Get.
    expect(drv, 'get document', 'G doc', kind=OK, revision=5, count=1, width=7)
    expect(drv, 'get absent document', 'G none', kind=OK, count=0)
    expect(drv, 'get other id', 'G other', kind=INVALID)
    expect(drv, 'get version 0', 'G v0', kind=INVALID)
    expect(drv, 'get NOT_FOUND status', 'G missing', kind=RPC, grpc=5, db=4)

    # KasumiState::point: the reply checks of kc_snapshot over the wire. The body is at
    # [start, end), 7 bytes; a reply that fails a check is DataLoss and is not asked again.
    expect(drv, 'point document', 'P doc', kind=OK, revision=5, count=1, pe=3, se=4, width=7)
    expect(drv, 'point absent', 'P none', kind=OK, revision=0, count=0, pe=3, se=4)
    expect(drv, 'point capacity then ok', 'P cap1', kind=OK, revision=5, count=1, ms_lo=10)
    for case in ['otherkey', 'otherid', 'newer', 'version0', 'otherinc', 'unknown', 'leadertime', 'two', 'nodocs']:
        expect(drv, 'point ' + case, 'P ' + case, kind=INVALID, grpc=15, ms_hi=1000)
    # Nesting past 64 is ResourceExhausted, which niue-core asks again; the second answer ends it.
    expect(drv, 'point over the depth budget', 'P deep', kind=RPC, grpc=14, db=12, ms_lo=10)

    # Mutate, one call: the write receipt checks.
    expect(drv, 'mutate receipt ok', 'M rpc ok ' + T, kind=OK, revision=7)
    for case in ['badcontract', 'rev0', 'unsorted', 'extra', 'missing', 'entryrev', 'badpath']:
        expect(drv, 'mutate receipt ' + case, 'M rpc %s %s' % (case, T), kind=INVALID)
    expect(drv, 'mutate escaped paths', 'M rpc escaped /a/~1x,/a~0/y', kind=OK, revision=7)
    expect(drv, 'mutate without targets', 'M rpc ok -', kind=LOCAL, grpc=3, sent=0)
    expect(drv, 'mutate unsorted targets', 'M rpc ok /a/c,/a/b', kind=LOCAL, grpc=3, sent=0)
    expect(drv, 'mutate UNIMPLEMENTED', 'M rpc zzz ' + T, kind=RPC, grpc=12, db=0)
    # niue-core's mutation rule.
    expect(drv, 'state mutate ok', 'M state ok ' + T, kind=OK, revision=7)
    expect(drv, 'state mutate capacity then ok', 'M state cap1ok ' + T, kind=OK, revision=8, ms_lo=10)
    expect(drv, 'state mutate failed, committed', 'M state failcommitted ' + T, kind=OK, revision=9)
    expect(drv, 'state mutate failed, no receipt', 'M state failnone ' + T, kind=UNKNOWN, grpc=2, db=13)
    expect(drv, 'state mutate failed, CONFLICT', 'M state failconflict ' + T, kind=CONFLICT, db=6)
    expect(drv, 'state mutate failed, SEALED', 'M state failrejected ' + T, kind=REJECTED, db=15)
    expect(drv, 'state mutate bad receipt, unknown', 'M state badcontract ' + T, kind=UNKNOWN, db=13)
    expect(drv, 'state mutate bad targets', 'M state ok -', kind=LOCAL, sent=0)
    # kyc-vault's conditional mutation.
    expect(drv, 'cond mutate ok', 'M cond ok ' + T, kind=OK, revision=7)
    expect(drv, 'cond mutate failed, committed', 'M cond failcommitted ' + T, kind=OK, revision=9)
    expect(drv, 'cond mutate failed, CONFLICT', 'M cond failconflict ' + T, kind=CONFLICT, db=6)
    expect(drv, 'cond mutate failed, SEALED', 'M cond failrejected ' + T, kind=RPC, grpc=14)
    expect(drv, 'cond mutate failed, no receipt', 'M cond failnone ' + T, kind=RPC, grpc=14)

    # Receipt lookups.
    expect(drv, 'receipt committed', 'R failcommitted ' + T, kind=OK, revision=9, db=0)
    expect(drv, 'receipt none', 'R failnone ' + T, kind=OK, revision=0, db=0)
    expect(drv, 'receipt rejected CONFLICT', 'R failconflict ' + T, kind=OK, db=6)
    expect(drv, 'receipt rejected SEALED', 'R failrejected ' + T, kind=OK, db=15)
    for case in ['badcode', 'otherscope', 'otherdigest', 'nonedigest', 'othertargets']:
        expect(drv, 'receipt ' + case, 'R %s %s' % (case, T), kind=INVALID)

    # Capacity admission.
    expect(drv, 'admission ok', 'A rpc ok', kind=OK, revision=9, pe=3, se=4)
    for case in ['tenant', 'epoch0', 'unknownfield', 'noassert', 'digest', 'incarnation', 'big', 'duplicate']:
        expect(drv, 'admission ' + case, 'A rpc ' + case, kind=INVALID)
    expect(drv, 'admission capacity, one call', 'A rpc cap1', kind=RPC, grpc=8, db=9)
    expect(drv, 'state admission capacity then ok', 'A state cap1s', kind=OK, revision=9, ms_lo=10)

    # The other RPCs.
    expect(drv, 'begin staged receipt', 'O 1', kind=OK, revision=4)
    expect(drv, 'append staged (revision 0)', 'O 2', kind=INVALID)
    expect(drv, 'staged status JSON', 'O 5', kind=OK, width=16)
    expect(drv, 'change feed envelope', 'O 7', kind=OK, width=14)
    expect(drv, 'close snapshot lease', 'O 11', kind=OK)
    expect(drv, 'collections', 'O 12', kind=OK, count=2)
    expect(drv, 'unimplemented RPC', 'O 4', kind=RPC, grpc=12)
    expect(drv, 'rpc number 0 refused', 'O 0', kind=LOCAL, sent=0)

    if slow:
        expect(drv, 'state mutate 20 s deadline', 'M state slow ' + T, timeout=60, kind=OK, revision=9,
               ms_lo=19000, ms_hi=26000)

    st = srv_stats(srv)
    check('server saw no bad token', st['bad_auth'] == 0, 'bad_auth=%d' % st['bad_auth'])
    t = st['timeouts']
    check('receipt lookups carry grpc-timeout', all(v != '-' for v in t.values()) and len(t) > 0, json.dumps(t))
    calls = st['calls']
    check('point requests in serde_json form', st.get('bad_point', 0) == 0, 'bad_point=%d' % st.get('bad_point', 0))
    check('point refused replies asked once', all(calls.get('point:' + c) == 1 for c in ['otherkey', 'newer', 'unknown']),
          'otherkey=%s newer=%s unknown=%s deep=%s' % tuple(calls.get('point:' + c) for c in ['otherkey', 'newer', 'unknown', 'deep']))
    check('snapshot cap2 took 3 calls', calls.get('snap:cap2') == 3, 'snap:cap2=%s' % calls.get('snap:cap2'))
    check('mutate failcommitted sent once', calls.get('mutate:failcommitted') == 2,
          'mutate:failcommitted=%s (one state, one cond)' % calls.get('mutate:failcommitted'))
    check('mutate cap1ok resent once', calls.get('mutate:cap1ok') == 2, 'mutate:cap1ok=%s' % calls.get('mutate:cap1ok'))
    n = calls.get('snap:capforever', 0)
    check('capacity retries are paced', 20 <= n <= 70, 'snap:capforever=%d calls in ~5 s' % n)


def mark(srv, key):
    srv.send('mark ' + key)
    while srv.line(30) != 'MARKED':
        pass


def srv_stats(srv):
    srv.send('stats')
    while True:
        line = srv.line(30)
        if line.startswith('STATS '):
            return json.loads(line[6:])


def footprint_kib(pid):
    """What the process really holds, in KiB: resident, compressed and swapped pages. The
    resident size alone rises and falls as a loaded machine pages the process out and in."""
    if sys.platform == 'darwin':
        info = (ctypes.c_uint64 * 64)()  # struct rusage_info_v4: a 16-byte UUID, then u64 fields
        if ctypes.CDLL('/usr/lib/libproc.dylib').proc_pid_rusage(pid, 4, ctypes.byref(info)) != 0:
            raise RuntimeError('proc_pid_rusage failed for %d' % pid)
        return info[2 + 7] // 1024  # ri_phys_footprint
    with open('/proc/%d/status' % pid) as f:
        fields = dict(l.split(':', 1) for l in f)
    return sum(int(fields[k].split()[0]) for k in ('RssAnon', 'VmSwap'))


class Stalls:
    """How long this machine stands still: the largest delay of a 5 ms ticker since `take`."""

    def __init__(self):
        self.worst = 0.0
        threading.Thread(target=self.tick, daemon=True).start()

    def tick(self):
        last = time.monotonic()
        while True:
            time.sleep(0.005)
            now = time.monotonic()
            self.worst = max(self.worst, now - last - 0.005)
            last = now

    def take(self):
        worst, self.worst = self.worst, 0.0
        return int(worst * 1000)


def sample(pid):
    held = footprint_kib(pid)
    out = subprocess.run(['lsof', '-n', '-P', '-p', str(pid)], capture_output=True, text=True).stdout
    lines = out.splitlines()[1:]
    tcp = sum(1 for l in lines if ' TCP ' in l)
    return held, len(lines), tcp


def leak(drv, calls):
    cmds = ['S rpc ok 4096', 'Q rpc rows 100', 'G doc', 'M rpc ok /a/b,/a/c', 'R failcommitted /a/b,/a/c',
            'A rpc ok', 'M rpc badcontract /a/b,/a/c', 'S rpc unavail 4096']
    samples = []
    bad = 0
    stalls = Stalls()
    t0 = time.time()
    for i in range(calls):
        a = ask(drv, cmds[i % len(cmds)])
        stall = stalls.take()
        want = INVALID if i % len(cmds) == 6 else (RPC if i % len(cmds) == 7 else OK)
        if a['kind'] != want:
            bad += 1
            # A call that ran out its deadline while the machine stood still is not told apart
            # here from a fault: it fails the case, and this line says which it was.
            print('  call %d %r: %s; the machine stood still for %d ms during it' % (i, cmds[i % len(cmds)], short(a), stall), flush=True)
        if i % (calls // 20 or 1) == 0:
            samples.append(sample(drv.p.pid))
    samples.append(sample(drv.p.pid))
    held = [s[0] for s in samples]
    fds = [s[1] for s in samples]
    tcp = [s[2] for s in samples]
    print('leak: %d calls in %.1f s, %d unexpected; footprint KiB %s; descriptors %s; TCP sockets %s' %
          (calls, time.time() - t0, bad, held, fds, tcp), flush=True)
    check('leak run answers', bad == 0, '%d unexpected' % bad)
    # No growth: after a warm-up fifth, the second half never exceeds the highest
    # reading of the first half by more than 1 MiB.
    early = held[len(held) // 5:len(held) // 2]
    late = held[len(held) // 2:]
    check('leak run memory does not grow', max(late) <= max(early) + 1024,
          'footprint first half %d..%d KiB, second half %d..%d KiB' % (min(early), max(early), min(late), max(late)))
    # Each worker opens its connection lazily, when it first gets a call, so the TCP
    # count may rise at any point, but never past 2 pools x 2 workers; every other
    # descriptor stays constant.
    other = [f - t for f, t in zip(fds, tcp)]
    check('leak run sockets bounded', max(tcp) <= 4, 'TCP sockets %d..%d (limit 4)' % (min(tcp), max(tcp)))
    check('leak run other descriptors flat', max(other) == min(other),
          'non-TCP descriptors %d..%d' % (min(other), max(other)))


def trust(argv, once, pki):
    """The protocol review's F1: a trust list that names no CA must refuse, never fall back to
    the system's default store. SSL_CERT_FILE and SSL_CERT_DIR point the default store at the
    very CA that signed the server, and the pin is the right one, so a fallback would connect
    and answer: only a refusal passes. The control shows that the same call works with the CA
    given."""
    certs = os.path.join(pki, 'default-store')
    os.makedirs(certs, exist_ok=True)
    with open(os.path.join(pki, 'ca.pem')) as f:
        ca = f.read()
    with open(os.path.join(certs, 'ca.pem'), 'w') as f:
        f.write(ca)
    env = dict(os.environ, SSL_CERT_FILE=os.path.join(pki, 'ca.pem'), SSL_CERT_DIR=certs)
    made = {'roots-empty.pem': '', 'roots-newline.pem': '\n', 'roots-text.pem': 'no certificate here\n',
            'roots-key.pem': open(os.path.join(pki, 'client.key')).read()}
    for name, text in made.items():
        with open(os.path.join(pki, name), 'w') as f:
            f.write(text)
    out = once(argv('pin-server.bin'), 'S rpc ok 4096', env)
    check('trust: control, the CA given', out[0] == 'READY' and out[1].startswith('A 0 '), ' | '.join(out[:2]))
    for name, ca in [('no trust list', '-'), ('empty trust file', 'roots-empty.pem')]:
        out = once(argv('pin-server.bin', ca=ca), 'S rpc ok 4096', env)
        check('trust: %s refused at connect' % name, out[0] == 'START FAILED', out[0])
    # Not empty but no certificate in it, or another CA: the handshake refuses, nothing is sent.
    for name, ca in [('newline only', 'roots-newline.pem'), ('text without a certificate', 'roots-text.pem'),
                     ('a key, no certificate', 'roots-key.pem'), ('an unrelated CA', 'other-ca.pem')]:
        out = once(argv('pin-server.bin', ca=ca), 'S rpc ok 4096', env)
        a = out[1].split() if len(out) > 1 and out[1].startswith('A ') else []
        refused = out[0] == 'START FAILED' or (out[0] == 'READY' and len(a) > 4 and a[1] != '0' and a[4] == '0')
        check('trust: %s refused' % name, refused, ' | '.join(out[:2]))


def told(peer, command, timeout=30):
    peer.send(command)
    return peer.line(timeout)


def peer_cases(driver, pki):
    """kc_state against peer.js, the stateful peer the services share: a write, its receipt and
    the read that follows are one story here, and the peer computes the digest itself."""
    peer = Proc([NODE, os.path.join(HERE, 'peer.js'), pki, '--token', TOKEN], 'peer')
    port = peer.line(30).split()[1]
    f = lambda n: os.path.join(pki, n)
    drv = Proc([driver, '127.0.0.1', port, f('ca.pem'), f('client.pem'), f('client.key'), TOKEN, f('pin-server.bin')], 'driver')
    try:
        if drv.line(30) != 'READY':
            raise RuntimeError('driver did not start against the peer')

        def write(name, key, body, condition=None, **want):
            op = {'op': 'put', 'collection': 'c', 'id': 'a', 'body': body}
            if condition is not None:
                op['expected'] = condition
            batch = json.dumps({'idempotency_key': key, 'operations': [op]}, separators=(',', ':'), ensure_ascii=False)
            digest = hashlib.sha256(batch.encode()).hexdigest()
            return expect(drv, 'peer: ' + name, 'W %s %s /c/a %s' % (key, digest, batch), **want)

        expect(drv, 'peer: absent document', 'P a', kind=OK, count=0, revision=0)
        write('insert', 'k1', {'n': 1}, 'absent', kind=OK, revision=2)
        expect(drv, 'peer: read it back', 'P a', kind=OK, count=1, revision=2, pe=1, se=1, width=len('{"n":1}'))
        write('insert again, another key', 'k2', {'n': 2}, 'absent', kind=CONFLICT, db=6)
        write('the first batch once more', 'k1', {'n': 1}, 'absent', kind=OK, revision=2)
        told(peer, 'fault Mutate lost')
        write('applied, answer lost: the receipt settles it', 'k3', {'n': 3}, {'version': 2}, kind=OK, revision=4)
        told(peer, 'fault Mutate lostnone')
        write('not applied, answer lost: unknown', 'k4', {'n': 4}, {'version': 4}, kind=UNKNOWN)
        write('  the same batch again applies', 'k4', {'n': 4}, {'version': 4}, kind=OK, revision=5)
        told(peer, 'fault Mutate sealed')
        write('sealed', 'k5', {'n': 5}, kind=REJECTED, db=15)
        told(peer, 'fault Mutate capacity 2')
        write('two capacity refusals, then applied', 'k6', {'n': 6}, {'version': 5}, kind=OK, revision=7, ms_lo=20)
        told(peer, 'interfere c a 1')
        write('a competing writer', 'k7', {'n': 7}, {'version': 7}, kind=CONFLICT, db=6)
        for mode in ('otherdigest', 'otherscope'):
            told(peer, 'fault Mutate lost')
            told(peer, 'fault Receipt ' + mode)
            write('receipt of %s: unknown' % mode[5:], 'k8' + mode, {'n': 8}, kind=UNKNOWN)
        told(peer, 'fault Mutate badreceipt')
        write('receipt names another document: settled by lookup', 'k9', {'n': 9}, kind=OK)
        for mode in ('otherkey', 'v0', 'newer', 'otherinc', 'extra'):
            told(peer, 'fault ReadSnapshot ' + mode)
            expect(drv, 'peer: point reply ' + mode, 'P a', kind=INVALID, grpc=15)
        told(peer, 'fault ReadSnapshot audit')
        expect(drv, 'peer: audit capacity, then ok', 'P a', kind=OK, count=1, ms_lo=10)
        told(peer, 'puts q ' + base64.b64encode(json.dumps([['r%d' % i, {'n': i}] for i in range(3)]).encode()).decode())
        expect(drv, 'peer: a page and its cursor', 'Q state {"collection":"q","sort":["-/n"],"limit":2} 2', kind=OK, count=2)
        st = json.loads(told(peer, 'stats')[6:])
        check('peer: every batch in serde_json form', st['noncanonical'] == 0 and st['refused'] == [], 'noncanonical=%d refused=%s' % (st['noncanonical'], st['refused']))
        # A mutation carries no grpc-timeout: the Rust client sends one only when it was given a
        # deadline of its own (kasumi-client lib.rs:400-409), and the services give it none.
        check('peer: every call authorized, all but mutations timed', st['bad_auth'] == 0 and set(st['untimed']) == {'Mutate'},
              'bad_auth=%d untimed=%s' % (st['bad_auth'], st['untimed']))
        check('peer: nothing applied twice', st['applied'] == 7, 'applied=%d replayed=%d rejected=%s' % (st['applied'], st['replayed'], st['rejected']))
        drv.send('X')
        drv.line(30)
    finally:
        drv.p.stdin.close()
        drv.p.wait(timeout=30)
        peer.send('quit')
        peer.p.wait(timeout=10)


def main():
    driver, pki = sys.argv[1], sys.argv[2]
    slow = '--slow' in sys.argv
    calls = int(sys.argv[sys.argv.index('--leak') + 1]) if '--leak' in sys.argv else 0
    srv = Proc([NODE, os.path.join(HERE, 'server.js'), pki], 'server')
    line = srv.line(30)
    if not line.startswith('PORT '):
        raise RuntimeError('server said ' + line)
    port = line.split()[1]
    def argv(pins, host='127.0.0.1', ca='ca.pem', cert='client.pem', key='client.key'):
        f = lambda n: '-' if n == '-' else os.path.join(pki, n)
        return [driver, host, port, f(ca), f(cert), f(key), TOKEN, f(pins)]

    def once(args, cmd, env=None):
        # One driver process: its start-up line, then the answer to `cmd` when it started.
        r = subprocess.run(args, capture_output=True, text=True, input=cmd + '\nX\n', timeout=60, env=env)
        return r.stdout.strip().split('\n')

    drv = Proc(argv('pin-server.bin'), 'driver')
    try:
        ready = drv.line(30)
        if ready != 'READY':
            raise RuntimeError('driver said ' + ready)
        trust(argv, once, pki)
        # Refused at connect, as kasumi-transport refuses them (lib.rs:612, 646-667).
        out = once(argv('-'), 'S rpc ok 4096')
        check('connect with no pins refused', out[0] == 'START FAILED', out[0])
        out = once(argv('pin-server.bin', host='localhost'), 'S rpc ok 4096')
        check('host given as a DNS name', out[0] == 'READY' and out[1].startswith('A 0 '), ' | '.join(out[:2]))
        # Two pins, the right one second: accepted.
        out = once(argv('pin-both.bin'), 'S rpc ok 4096')
        check('two pins, the right one second', out[0] == 'READY' and out[1].startswith('A 0 '), ' | '.join(out[:2]))
        # A wrong pin: the Rust channel fails at connect (it connects eagerly); this client
        # connects on the first call, which fails in the handshake with nothing sent.
        out = once(argv('pin-wrong.bin'), 'S rpc ok 4096')
        wrong = out[1].split() if len(out) > 1 and out[1].startswith('A ') else []
        check('wrong pin refused in the handshake', out[0] == 'READY' and len(wrong) > 4 and wrong[1] != '0'
              and wrong[4] == '0', ' | '.join(out[:2]))
        cases(drv, srv, slow)
        peer_cases(driver, pki)
        if calls:
            leak(drv, calls)
        drv.send('X')
        bye = drv.line(30)
        check('driver closes', bye == 'BYE', bye)
    finally:
        try:
            drv.p.stdin.close()
        except BrokenPipeError:
            pass
        drv.p.wait(timeout=30)
        srv.send('quit')
        srv.p.wait(timeout=10)
    failed = [n for n, ok in results if not ok]
    print('%d passed, %d failed' % (len(results) - len(failed), len(failed)))
    if failed:
        print('failed: ' + ', '.join(failed))
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
