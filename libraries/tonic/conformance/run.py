#!/opt/homebrew/bin/python3.12
"""Conformance run of the tonic library against the Node HTTP/2 gRPC server (loopback).

    run.py DRIVER PKI_DIR [--leak CALLS] [--only CASES]

DRIVER is the built conformance/client binary; PKI_DIR holds the throwaway PKI made by
make_certs.sh. Prints every case with what was observed and PASS or FAIL, then a summary;
exits 1 when any case fails. `--leak CALLS` adds the long run (CALLS echo calls, then a
reconnect-churn run) that samples the driver's memory footprint and open descriptors.
Standard library only.
"""
import ctypes
import json
import os
import queue
import socket
import subprocess
import sys
import threading
import time
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
NODE = '/opt/homebrew/bin/node'

OK, STATUS, PROTOCOL, TRANSPORT, TIMEOUT, LOCAL = 0, 1, 2, 3, 4, 5


class Lines:
    """Lines of a process's standard output, read by a thread (select() on a buffered pipe
    misses lines already in Python's buffer)."""

    def __init__(self, proc):
        self.q = queue.Queue()
        t = threading.Thread(target=self.pump, args=(proc,), daemon=True)
        t.start()

    def pump(self, proc):
        for line in proc.stdout:
            self.q.put(line.rstrip('\n'))
        self.q.put(None)


def readline(proc, timeout, what):
    """One line of `proc`'s standard output within `timeout` seconds."""
    try:
        line = proc.lines.q.get(timeout=timeout)
    except queue.Empty:
        raise RuntimeError('no line from %s within %d s' % (what, timeout))
    if line is None:
        proc.lines.q.put(None)
        raise RuntimeError('%s exited (status %s)' % (what, proc.poll()))
    return line


class Stalls:
    """How long this machine stands still: the largest delay of a 5 ms ticker since `take`.
    Printed beside the long run, so that a call that ran out its deadline there can be told
    from a machine that stopped; it never turns a failure into a pass."""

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


class Server:
    def __init__(self, pki):
        self.proc = subprocess.Popen([NODE, os.path.join(HERE, 'server.js'), pki, 'localhost'],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        self.proc.lines = Lines(self.proc)
        line = readline(self.proc, 30, 'server')
        if not line.startswith('PORTS '):
            raise RuntimeError('server said ' + line)
        self.ports = {k: int(v) for k, v in (kv.split('=') for kv in line[6:].split())}

    def stats(self):
        self.proc.stdin.write('stats\n')
        self.proc.stdin.flush()
        while True:
            line = readline(self.proc, 30, 'server')
            if line.startswith('STATS '):
                return json.loads(line[6:])

    def stop(self):
        try:
            self.proc.stdin.write('quit\n')
            self.proc.stdin.flush()
        except BrokenPipeError:
            pass
        self.proc.wait(timeout=10)


FIELDS = ['id', 'ok', 'kind', 'code', 'sent', 'refused', 'fresh', 'h2', 'http', 'net',
          'body_len', 'adler', 'msg', 'details_len', 'ms']


class Driver:
    def __init__(self, binary, args, name):
        self.name = name
        self.args = [str(a) for a in args]
        self.proc = subprocess.Popen([binary] + self.args, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     text=True, bufsize=1)
        self.proc.lines = Lines(self.proc)
        self.first = readline(self.proc, 30, name)
        self.next_id = 1

    def send(self, line):
        self.proc.stdin.write(line + '\n')
        self.proc.stdin.flush()

    def call(self, path, length=5, fill=7, timeout=10000, max_recv=4194304, timed=1, token=0, wait=60):
        i = self.next_id
        self.next_id += 1
        self.send('C %d %s %d %d %d %d %d %d' % (i, path, length, fill, timeout, max_recv, timed, token))
        line = readline(self.proc, wait, self.name)
        parts = line.split(' ')
        if parts[0] != 'R' or len(parts) != 16:
            raise RuntimeError('%s answered %r' % (self.name, line))
        r = {}
        for k, v in zip(FIELDS, parts[1:]):
            if k == 'msg':
                r[k] = '' if v == '-' else bytes.fromhex(v).decode('utf-8', 'replace')
            else:
                r[k] = int(v)
        r['want_adler'] = zlib.adler32(bytes((j + fill) % 251 for j in range(length))) if length < 50_000_000 else None
        return r

    def parallel(self, path, calls, tasks, length, timeout, max_recv, every, on_progress=None, wait=3600):
        i = self.next_id
        self.next_id += 1
        self.send('P %d %d %d %s %d %d %d %d' % (i, calls, tasks, path, length, timeout, max_recv, every))
        end = time.time() + wait
        while True:
            line = readline(self.proc, max(1, end - time.time()), self.name)
            parts = line.split(' ')
            if parts[0] == 'G' and on_progress:
                on_progress(int(parts[2]), int(parts[3]))
            elif parts[0] == 'S':
                keys = ['done', 'ok', 'bad', 'failed', 'first_kind', 'first_code', 'ms', 'refused']
                return dict(zip(keys, (int(x) for x in parts[2:])))
            elif parts[0] == 'E':
                raise RuntimeError('%s refused the P command' % self.name)

    def wait_ms(self, ms):
        self.send('W %d' % ms)
        readline(self.proc, ms / 1000 + 30, self.name)

    def stop(self):
        try:
            self.send('Q')
            readline(self.proc, 30, self.name)
        except Exception:
            pass
        try:
            self.proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()
        return self.proc.returncode


class Run:
    def __init__(self):
        self.passed = 0
        self.failed = []

    def check(self, name, r, cond, want):
        shown = r
        if isinstance(r, dict) and 'body_len' in r:
            shown = {k: r[k] for k in FIELDS[1:] if k in r and k != 'adler'}
        if cond:
            self.passed += 1
            print('PASS %-34s %s' % (name, shown))
        else:
            self.failed.append(name)
            print('FAIL %-34s want %s; got %s' % (name, want, shown))
        sys.stdout.flush()


def expect(run, name, r, **want):
    bad = [k for k, v in want.items() if r.get(k) != v]
    run.check(name, r, not bad, ' '.join('%s=%s' % kv for kv in want.items()))


def echo_ok(run, name, r, fresh=None):
    cond = r['ok'] == 1 and r['kind'] == OK and r['code'] == 0 and r['sent'] == 1 and r['http'] == 200 \
        and r['adler'] == r['want_adler']
    if fresh is not None:
        cond = cond and r['fresh'] == fresh
    run.check(name, r, cond, 'ok=1 kind=0 code=0 body intact' + ('' if fresh is None else ' fresh=%d' % fresh))


def free_port():
    s = socket.socket()
    s.bind(('127.0.0.1', 0))
    p = s.getsockname()[1]
    s.close()
    return p


def target(pki, port, ca='ca.pem', cert='client.pem', key='client.key', pins='pin-both.bin',
           name='localhost', host='127.0.0.1', workers=1, queue=4, authority=None):
    f = lambda x: '-' if x == '-' else os.path.join(pki, x)
    return [host, port, name, authority or 'localhost:%d' % port, f(ca), f(cert), f(key), f(pins),
            workers, queue]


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


def sample(pid):
    held = footprint_kib(pid)
    out = subprocess.run(['lsof', '-n', '-P', '-p', str(pid)], capture_output=True, text=True).stdout
    fds = sum(1 for l in out.splitlines()[1:] if l.split()[3][:1].isdigit())
    return held, fds


def cases(run, binary, pki, srv):
    main = srv.ports['main']
    d = Driver(binary, target(pki, main), 'driver')
    run.check('driver starts', d.first, d.first == 'READY', 'READY')

    # Success, sizes, flow control.
    echo_ok(run, 'echo 5 octets (connects)', d.call('/t.T/echo'), fresh=1)
    echo_ok(run, 'echo empty message (reuses)', d.call('/t.T/echo', length=0), fresh=0)
    echo_ok(run, 'echo 1 MiB (send flow control)', d.call('/t.T/echo', length=1 << 20), fresh=0)
    echo_ok(run, 'echo 3000 in 1-octet DATA', d.call('/t.T/chunked', length=3000))
    r = d.call('/t.T/big.4194304', max_recv=4194304)
    run.check('4 MiB response (recv windows)', r, r['ok'] == 1 and r['body_len'] == 4194304, 'ok body_len=4194304')
    echo_ok(run, 'grpc-encoding identity accepted', d.call('/t.T/identity'))

    # Request metadata.
    r = d.call('/t.T/meta', timeout=3000, timed=1, token=10)
    fields = dict(kv.split('=', 1) for kv in r['msg'].split(';')) if r['ok'] else {}
    t = fields.get('timeout', '-')
    unit = {'H': 3600000, 'M': 60000, 'S': 1000, 'm': 1, 'u': 0.001, 'n': 0.000001}
    tms = int(t[:-1]) * unit[t[-1]] if t != '-' and t[-1] in unit else -1
    run.check('request metadata, grpc-timeout', r,
              fields.get('te') == 'trailers' and fields.get('ct') == 'application/grpc'
              and fields.get('auth') == 'Bearer ' + 'a' * 10 and fields.get('authority') == 'localhost:%d' % main
              and 1500 < tms <= 3000, 'te, content-type, Bearer token, authority, 1500 < timeout <= 3000 ms')
    r = d.call('/t.T/meta', timeout=3000, timed=0, token=0)
    run.check('no grpc-timeout when not timed', r, r['ok'] == 1 and 'timeout=-' in r['msg'] and 'auth=-' in r['msg'],
              'timeout=- auth=-')
    r = d.call('/t.T/meta', timeout=0, timed=1)
    run.check('no grpc-timeout without deadline', r, r['ok'] == 1 and 'timeout=-' in r['msg'], 'timeout=-')

    # Every grpc-status, trailers-only.
    for code in range(1, 17):
        r = d.call('/t.T/status.%d' % code)
        run.check('trailers-only grpc-status %d' % code, r,
                  r['ok'] == 0 and r['kind'] == STATUS and r['code'] == code and r['sent'] == 1
                  and r['msg'] == 'fail %d café' % code, 'kind=1 code=%d message decoded' % code)
    expect(run, 'trailers-only grpc-status 0', d.call('/t.T/okonly'), ok=0, kind=PROTOCOL, code=13)
    expect(run, 'status after message', d.call('/t.T/after.3'), ok=0, kind=STATUS, code=3, msg='after 3')
    r = d.call('/t.T/rawmsg.caf%C3%A9')
    expect(run, 'grpc-message UTF-8', r, kind=STATUS, code=9, msg='café')
    expect(run, 'grpc-message %FF (not UTF-8)', d.call('/t.T/rawmsg.%FF'), kind=PROTOCOL, code=2)
    expect(run, 'grpc-message truncated UTF-8', d.call('/t.T/rawmsg.%E2%82'), kind=PROTOCOL, code=2)
    expect(run, 'grpc-message bad percent kept', d.call('/t.T/rawmsg.a%zz'), kind=STATUS, code=9, msg='a%zz')
    expect(run, 'details decoded', d.call('/t.T/details'), kind=STATUS, code=6, details_len=38)
    expect(run, 'details not base64', d.call('/t.T/baddetails'), kind=PROTOCOL, code=13)
    expect(run, 'unknown method (server 12)', d.call('/t.T/nosuch'), kind=STATUS, code=12)

    # Missing and malformed trailers.
    expect(run, 'trailers without grpc-status', d.call('/t.T/nostatus'), ok=0, kind=PROTOCOL, code=2)
    expect(run, 'grpc-status abc', d.call('/t.T/badstatus.abc'), ok=0, kind=PROTOCOL, code=2)
    expect(run, 'grpc-status 17', d.call('/t.T/badstatus.17'), ok=0, kind=PROTOCOL, code=2)
    expect(run, 'grpc-status 00', d.call('/t.T/badstatus.00'), ok=0, kind=PROTOCOL, code=2)
    expect(run, 'no trailers (END_STREAM on DATA)', d.call('/t.T/notrailers'), ok=0, kind=PROTOCOL, code=2)
    expect(run, '200 HEADERS END_STREAM only', d.call('/t.T/empty200'), ok=0, kind=PROTOCOL, code=2)
    for http, code in [(400, 13), (401, 16), (403, 7), (404, 12), (429, 14), (500, 2), (502, 14), (503, 14), (504, 14)]:
        expect(run, 'HTTP %d without grpc-status' % http, d.call('/t.T/http.%d' % http), ok=0, kind=PROTOCOL, code=code)

    # Malformed bodies.
    expect(run, 'compressed flag, no encoding', d.call('/t.T/compressed'), ok=0, kind=PROTOCOL, code=13)
    expect(run, 'flag 2', d.call('/t.T/badflag'), ok=0, kind=PROTOCOL, code=13)
    expect(run, 'grpc-encoding gzip', d.call('/t.T/gzip'), ok=0, kind=PROTOCOL, code=12)
    expect(run, 'two messages', d.call('/t.T/two'), ok=0, kind=PROTOCOL, code=13)
    expect(run, 'partial message', d.call('/t.T/partial'), ok=0, kind=PROTOCOL, code=13)
    expect(run, 'status 0 without message', d.call('/t.T/nomsg'), ok=0, kind=PROTOCOL, code=13)

    # Size limits.
    expect(run, 'response over limit', d.call('/t.T/big.2000', max_recv=1000), ok=0, kind=PROTOCOL, code=11)
    expect(run, 'response at limit', d.call('/t.T/big.2000', max_recv=2000), ok=1, body_len=2000)
    expect(run, 'announced 2^31-1', d.call('/t.T/announce.2147483647', max_recv=16777216), ok=0, kind=PROTOCOL, code=11)
    expect(run, 'request over max_send', d.call('/t.T/echo', length=16777217), ok=0, kind=LOCAL, code=11, sent=0)
    echo_ok(run, 'echo after size failures', d.call('/t.T/echo'))

    # Deadlines.
    r = d.call('/t.T/slow.300', timeout=5000)
    run.check('slow 300 ms within 5 s', r, r['ok'] == 1 and r['ms'] >= 290, 'ok ms>=290')
    r = d.call('/t.T/slow.3000', timeout=400)
    run.check('slow 3 s, deadline 400 ms', r, r['ok'] == 0 and r['kind'] == TIMEOUT and r['code'] == 4
              and r['sent'] == 1 and 350 <= r['ms'] <= 2000, 'kind=4 code=4 sent=1 350<=ms<=2000')
    echo_ok(run, 'connection kept after timeout', d.call('/t.T/echo'), fresh=0)
    before = srv.stats()['client_cancels']
    r = d.call('/t.T/stall', timeout=400)
    run.check('stalled (no headers)', r, r['kind'] == TIMEOUT and r['code'] == 4 and r['sent'] == 1, 'kind=4 code=4')
    r = d.call('/t.T/stallbody', timeout=400)
    run.check('stalled after headers', r, r['kind'] == TIMEOUT and r['code'] == 4 and r['sent'] == 1, 'kind=4 code=4')
    echo_ok(run, 'echo after stalls', d.call('/t.T/echo'), fresh=0)
    time.sleep(0.2)
    after = srv.stats()['client_cancels']
    run.check('stalled streams cancelled (RST_STREAM 8)', {'cancels': after - before}, after - before >= 2,
              'server saw >= 2 client cancels')

    # Stream resets.
    expect(run, 'RST REFUSED_STREAM', d.call('/t.T/reset.7'), ok=0, kind=PROTOCOL, code=14, refused=1, h2=7)
    expect(run, 'RST INTERNAL_ERROR', d.call('/t.T/reset.2'), ok=0, kind=PROTOCOL, code=13, h2=2)
    expect(run, 'RST CANCEL before headers', d.call('/t.T/reset.8'), ok=0, kind=PROTOCOL, code=1, h2=8)
    expect(run, 'RST ENHANCE_YOUR_CALM', d.call('/t.T/reset.11'), ok=0, kind=PROTOCOL, code=8)
    expect(run, 'RST NO_ERROR before headers', d.call('/t.T/reset.0'), ok=0, kind=PROTOCOL, code=13)
    expect(run, 'RST NO_ERROR after headers', d.call('/t.T/resetafter.0'), ok=0, kind=PROTOCOL, code=2, h2=0)
    expect(run, 'RST NO_ERROR mid-message', d.call('/t.T/resetmid'), ok=0, kind=PROTOCOL, code=13, h2=0)
    expect(run, 'RST INTERNAL after headers', d.call('/t.T/resetafter.2'), ok=0, kind=PROTOCOL, code=13, h2=2)
    expect(run, 'empty END_STREAM after headers', d.call('/t.T/endempty'), ok=0, kind=PROTOCOL, code=2)
    expect(run, 'END_STREAM after prefix only', d.call('/t.T/endprefix'), ok=0, kind=PROTOCOL, code=2)
    expect(run, 'END_STREAM mid-prefix', d.call('/t.T/endcut.3'), ok=0, kind=PROTOCOL, code=13)
    expect(run, 'END_STREAM mid-message', d.call('/t.T/endcut.7'), ok=0, kind=PROTOCOL, code=13)
    echo_ok(run, 'echo after resets', d.call('/t.T/echo'), fresh=0)

    # GOAWAY and dropped connections, then reconnect.
    s0 = srv.stats()['sessions']
    echo_ok(run, 'echo then GOAWAY', d.call('/t.T/goaway'))
    d.wait_ms(300)
    echo_ok(run, 'reconnect after GOAWAY', d.call('/t.T/echo'), fresh=1)
    expect(run, 'GOAWAY below our stream', d.call('/t.T/refuse'), ok=0, refused=1, sent=1, code=13)
    d.wait_ms(300)
    echo_ok(run, 'reconnect after refusing GOAWAY', d.call('/t.T/echo'), fresh=1)
    expect(run, 'drop before response', d.call('/t.T/dropbefore'), ok=0, kind=TRANSPORT, code=2, sent=1)
    echo_ok(run, 'reconnect after drop', d.call('/t.T/echo'), fresh=1)
    expect(run, 'drop mid-response', d.call('/t.T/dropafter'), ok=0, kind=TRANSPORT, code=2, sent=1)
    echo_ok(run, 'reconnect after mid drop', d.call('/t.T/echo'), fresh=1)
    r = d.call('/t.T/destroy')
    run.check('session destroyed mid-call', r, r['ok'] == 0 and r['sent'] == 1 and r['code'] in (2, 13),
              'ok=0 sent=1 code 2 or 13')
    echo_ok(run, 'reconnect after destroy', d.call('/t.T/echo'), fresh=1)
    st = srv.stats()
    run.check('one new connection per reconnect', st, st['sessions'] - s0 == 5, 'sessions +5')
    run.check('server saw no bad request', st, st['bad'] == 0, 'bad=0')
    run.check('driver exits cleanly', d.stop(), d.proc.returncode == 0, 'exit 0')

    # Connection failures, each with its own driver.
    def one(name, args, path='/t.T/echo', timeout=10000, wait=60):
        x = Driver(binary, args, name)
        if x.first != 'READY':
            x.stop()
            return x.first
        r = x.call(path, timeout=timeout, wait=wait)
        x.stop()
        return r

    r = one('closed port', target(pki, free_port()))
    expect(run, 'connection refused', r, ok=0, kind=TRANSPORT, code=14, sent=0, fresh=1)
    r = one('wrong CA', target(pki, main, ca='other-ca.pem'))
    expect(run, 'server not trusted', r, ok=0, kind=TRANSPORT, code=14, sent=0)
    r = one('wrong name', target(pki, main, name='wrong.test'))
    expect(run, 'server name mismatch', r, ok=0, kind=TRANSPORT, code=14, sent=0)
    r = one('ip name', target(pki, main, name='127.0.0.1'))
    echo_ok(run, 'IP address SAN', r)
    r = one('wrong pin', target(pki, main, pins='pin-wrong.bin'))
    expect(run, 'pin mismatch', r, ok=0, kind=TRANSPORT, code=14, sent=0)
    r = one('no pins', target(pki, main, pins='-'))
    echo_ok(run, 'no pins configured', r)
    r = one('empty trust', target(pki, main, ca='-'))
    run.check('empty trust list refused at start', r, r == 'START FAILED', 'START FAILED')
    r = one('cert without key', target(pki, main, key='-'))
    run.check('certificate without key refused', r, r == 'START FAILED', 'START FAILED')
    r = one('no client cert', target(pki, main, cert='-', key='-'))
    run.check('server requires client cert', r, isinstance(r, dict) and r['ok'] == 0 and r['code'] in (2, 14),
              'ok=0 code 2 or 14')
    r = one('alpn', target(pki, srv.ports['alpn']))
    expect(run, 'no ALPN h2', r, ok=0, kind=TRANSPORT, code=14, sent=0)
    r = one('stall bound', target(pki, srv.ports['stall']), timeout=1000)
    run.check('handshake stalls, call deadline', r, r['kind'] == TIMEOUT and r['code'] == 4 and r['sent'] == 0
              and 900 <= r['ms'] <= 3000, 'kind=4 code=4 sent=0 ~1 s')
    r = one('stall connect', target(pki, srv.ports['stall']), timeout=0, wait=60)
    run.check('handshake stalls, connect timeout', r, r['kind'] == TRANSPORT and r['code'] == 14 and r['sent'] == 0
              and 4500 <= r['ms'] <= 8000, 'kind=3 code=14 sent=0 ~5 s')

    # Pool behaviour.
    # A full pool makes a call wait in line for room until its deadline, as the Rust channel's
    # tower buffer does (kasumi-transport lib.rs:679-680).
    x = Driver(binary, target(pki, main, workers=1, queue=0), 'full pool')
    s = x.parallel('/t.T/slow.300', 8, 4, 5, 5000, 1024, 1000)
    run.check('full pool waits for room', s, s['done'] == 8 and s['ok'] == 8 and 2300 <= s['ms'] <= 4900,
              'ok=8, about 8 x 300 ms on one connection')
    s = x.parallel('/t.T/slow.300', 4, 4, 5, 500, 1024, 1000)
    run.check('full pool: the wait ends at the deadline', s,
              s['done'] == 4 and s['ok'] == 1 and s['failed'] == 3 and s['first_kind'] == TIMEOUT
              and s['first_code'] == 4 and 450 <= s['ms'] <= 1500,
              'ok=1, 3 DEADLINE_EXCEEDED at about 500 ms')
    s = x.parallel('/t.T/slow.200', 4, 4, 5, 0, 1024, 1000)
    run.check('full pool, no deadline: waits until room', s, s['done'] == 4 and s['ok'] == 4
              and 750 <= s['ms'] <= 3000, 'ok=4, about 4 x 200 ms')
    # In arrival order: a task that finished a call must not take the slot again before the
    # seven that wait. Without the line some task waits out its 5 s here.
    s = x.parallel('/t.T/slow.5', 200, 8, 5, 5000, 1024, 1000)
    run.check('full pool: nobody is starved', s, s['done'] == 200 and s['ok'] == 200,
              'ok=200 of 8 tasks on one connection, 5 s each')
    x.stop()
    x = Driver(binary, target(pki, main, workers=1, queue=8), 'queued deadline')
    s = x.parallel('/t.T/slow.400', 4, 4, 5, 700, 1024, 1000)
    x.stop()
    run.check('deadline while queued', s, s['done'] == 4 and s['failed'] >= 1 and s['first_kind'] == TIMEOUT
              and s['first_code'] == 4, 'some DEADLINE_EXCEEDED')
    x = Driver(binary, target(pki, main, workers=4, queue=64), 'parallel')
    s = x.parallel('/t.T/echo', 2000, 16, 1000, 10000, 4096, 1000)
    x.stop()
    run.check('2000 calls on 16 tasks, 4 conns', s, s['ok'] == 2000 and s['bad'] == 0, 'ok=2000 bad=0')


def leak(run, binary, pki, srv, calls):
    main = srv.ports['main']
    workers = 8
    d = Driver(binary, target(pki, main, workers=workers, queue=64), 'leak')
    run.check('leak driver starts', d.first, d.first == 'READY', 'READY')
    pid = d.proc.pid
    samples = []
    stalls = Stalls()

    def progress(done, ok):
        held, fds = sample(pid)
        st = srv.stats()
        samples.append((done, held, fds, st['live_sessions'], st['open_streams']))
        print('  sample calls=%d ok=%d footprint_kib=%d fds=%d server_live_sessions=%d open_streams=%d longest_stall_ms=%d'
              % (done, ok, held, fds, st['live_sessions'], st['open_streams'], stalls.take()))
        sys.stdout.flush()

    held0, fds0 = sample(pid)
    print('  before: footprint_kib=%d fds=%d' % (held0, fds0))
    s0 = srv.stats()['sessions']
    s = d.parallel('/t.T/echo', calls, 32, 256, 10000, 4096, max(1, calls // 20), progress)
    print('  summary %s' % s)
    run.check('%d echo calls all ok' % calls, s, s['ok'] == calls and s['bad'] == 0 and s['failed'] == 0,
              'ok=%d' % calls)
    st = srv.stats()
    run.check('no reconnects during the run', st, st['sessions'] - s0 <= workers, 'sessions <= %d' % workers)
    warm = [x for x in samples if x[0] >= calls // 5]
    if warm:
        base_held, base_fds = warm[0][1], warm[0][2]
        top_held = max(x[1] for x in warm)
        last_held, last_fds = warm[-1][1], warm[-1][2]
        top_fds = max(x[2] for x in warm)
        grow = top_held - base_held
        run.check('footprint flat after warm-up', (base_held, top_held, last_held),
                  grow <= max(4096, base_held // 10), 'max - first <= max(4 MiB, 10%)')
        run.check('descriptors flat', (base_fds, top_fds, last_fds), top_fds - base_fds <= 2, 'growth <= 2')
    # Reconnect churn: every 50th stream of a connection ends with GOAWAY and close.
    churn = max(1000, calls // 5)
    samples.clear()
    s0 = srv.stats()['sessions']
    s = d.parallel('/t.T/churn.50', churn, 16, 256, 10000, 4096, max(1, churn // 10), progress)
    print('  churn summary %s' % s)
    st = srv.stats()
    run.check('%d churn calls' % churn, s, s['done'] == churn and s['bad'] == 0 and s['failed'] == s['refused'],
              'done, none corrupted, every failure refused by GOAWAY (not processed)')
    print('  churn: %d new connections; %d calls refused by a GOAWAY that crossed the request'
          % (st['sessions'] - s0, s['refused']))
    time.sleep(1)
    held1, fds1 = sample(pid)
    st = srv.stats()
    print('  after churn: footprint_kib=%d fds=%d server_live_sessions=%d' % (held1, fds1, st['live_sessions']))
    if warm:
        run.check('descriptors after churn', (fds0, base_fds, fds1), fds1 <= base_fds + 2, 'fds <= warm + 2')
    run.check('leak driver exits cleanly', d.stop(), d.proc.returncode == 0, 'exit 0')


def main():
    binary, pki = sys.argv[1], sys.argv[2]
    leak_calls = int(sys.argv[sys.argv.index('--leak') + 1]) if '--leak' in sys.argv else 0
    srv = Server(pki)
    print('server ports %s' % srv.ports)
    run = Run()
    try:
        if '--leak-only' not in sys.argv:
            cases(run, binary, pki, srv)
        if leak_calls:
            leak(run, binary, pki, srv, leak_calls)
    except Exception as e:
        run.failed.append('aborted: %s' % e)
        print('ABORTED %s' % e)
    finally:
        st = srv.stats()
        print('server stats %s' % st)
        srv.stop()
    print('%d passed, %d failed%s' % (run.passed, len(run.failed), (': ' + ', '.join(run.failed)) if run.failed else ''))
    sys.exit(1 if run.failed else 0)


if __name__ == '__main__':
    main()
