#!/opt/homebrew/bin/python3.12
"""Conformance run of kasumi_client against a Kasumi-shaped Node gRPC server (loopback).

    run.py DRIVER PKI_DIR [--slow] [--leak CALLS]

DRIVER is the built conformance/client binary; PKI_DIR holds the throwaway PKI made by
../tonic/conformance/make_certs.sh. Each case sends one command to the driver, compares
the answer with the expected one and prints PASS or FAIL; exits 1 when any case fails.
`--slow` adds the 20-second mutation-deadline case. `--leak CALLS` adds a long run of
mixed calls that samples the driver's RSS and open descriptors. Standard library only.
"""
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
    expect(drv, 'state snapshot capacity to 5 s', 'S state capforever 4096', kind=RPC, grpc=(8, 4), db=(9, 0),
           ms_lo=4000, ms_hi=5600)
    expect(drv, 'state snapshot 8 without code', 'S state nodetails 4096', kind=RPC, grpc=(8, 4), db=0,
           ms_lo=4000, ms_hi=5600)
    expect(drv, 'state snapshot oversize retried', 'S state big 4096', kind=(INVALID, RPC), grpc=(8, 4), db=0,
           ms_lo=4000, ms_hi=5600)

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
    check('snapshot cap2 took 3 calls', calls.get('snap:cap2') == 3, 'snap:cap2=%s' % calls.get('snap:cap2'))
    check('mutate failcommitted sent once', calls.get('mutate:failcommitted') == 2,
          'mutate:failcommitted=%s (one state, one cond)' % calls.get('mutate:failcommitted'))
    check('mutate cap1ok resent once', calls.get('mutate:cap1ok') == 2, 'mutate:cap1ok=%s' % calls.get('mutate:cap1ok'))
    n = calls.get('snap:capforever', 0)
    check('capacity retries are paced', 20 <= n <= 70, 'snap:capforever=%d calls in ~5 s' % n)


def srv_stats(srv):
    srv.send('stats')
    while True:
        line = srv.line(30)
        if line.startswith('STATS '):
            return json.loads(line[6:])


def sample(pid):
    rss = int(subprocess.run(['ps', '-o', 'rss=', '-p', str(pid)], capture_output=True, text=True).stdout.strip() or 0)
    out = subprocess.run(['lsof', '-n', '-P', '-p', str(pid)], capture_output=True, text=True).stdout
    lines = out.splitlines()[1:]
    tcp = sum(1 for l in lines if ' TCP ' in l)
    return rss, len(lines), tcp


def leak(drv, calls):
    cmds = ['S rpc ok 4096', 'Q rpc rows 100', 'G doc', 'M rpc ok /a/b,/a/c', 'R failcommitted /a/b,/a/c',
            'A rpc ok', 'M rpc badcontract /a/b,/a/c', 'S rpc unavail 4096']
    samples = []
    bad = 0
    t0 = time.time()
    for i in range(calls):
        a = ask(drv, cmds[i % len(cmds)])
        want = INVALID if i % len(cmds) == 6 else (RPC if i % len(cmds) == 7 else OK)
        if a['kind'] != want:
            bad += 1
        if i % (calls // 20 or 1) == 0:
            samples.append(sample(drv.p.pid))
    samples.append(sample(drv.p.pid))
    rss = [s[0] for s in samples]
    fds = [s[1] for s in samples]
    tcp = [s[2] for s in samples]
    print('leak: %d calls in %.1f s, %d unexpected; RSS KiB %s; descriptors %s; TCP sockets %s' %
          (calls, time.time() - t0, bad, rss, fds, tcp), flush=True)
    check('leak run answers', bad == 0, '%d unexpected' % bad)
    # No growth: after a warm-up fifth, the second half never exceeds the highest
    # reading of the first half by more than 1 MiB. (The host may reclaim pages under
    # load, so readings can fall; a fall is not growth.)
    early = rss[len(rss) // 5:len(rss) // 2]
    late_rss = rss[len(rss) // 2:]
    check('leak run RSS does not grow', max(late_rss) <= max(early) + 1024,
          'RSS first half %d..%d KiB, second half %d..%d KiB' % (min(early), max(early), min(late_rss), max(late_rss)))
    # Each worker opens its connection lazily, when it first gets a call, so the TCP
    # count may rise at any point, but never past 2 pools x 2 workers; every other
    # descriptor stays constant.
    other = [f - t for f, t in zip(fds, tcp)]
    check('leak run sockets bounded', max(tcp) <= 4, 'TCP sockets %d..%d (limit 4)' % (min(tcp), max(tcp)))
    check('leak run other descriptors flat', max(other) == min(other),
          'non-TCP descriptors %d..%d' % (min(other), max(other)))


def main():
    driver, pki = sys.argv[1], sys.argv[2]
    slow = '--slow' in sys.argv
    calls = int(sys.argv[sys.argv.index('--leak') + 1]) if '--leak' in sys.argv else 0
    srv = Proc([NODE, os.path.join(HERE, 'server.js'), pki], 'server')
    line = srv.line(30)
    if not line.startswith('PORT '):
        raise RuntimeError('server said ' + line)
    port = line.split()[1]
    drv = Proc([driver, '127.0.0.1', port, os.path.join(pki, 'ca.pem'), os.path.join(pki, 'client.pem'),
                os.path.join(pki, 'client.key'), TOKEN], 'driver')
    try:
        ready = drv.line(30)
        if ready != 'READY':
            raise RuntimeError('driver said ' + ready)
        # A client without a trust list is refused at connect.
        bare = subprocess.run([driver, '127.0.0.1', port, '-', '-', '-', TOKEN], capture_output=True, text=True,
                              input='', timeout=30)
        check('connect without trust list refused', 'START FAILED' in bare.stdout, bare.stdout.strip())
        cases(drv, srv, slow)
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
