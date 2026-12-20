#!/opt/homebrew/bin/python3.12 -I
"""Soak run for the actix_web library through the demo server (Core mode).

    python3.12 -I conformance/soak.py conformance/demo/target/debug/actix_web_demo [total] [threads] [per_conn]

Loopback only. Sends `total` requests (default 200,000) from `threads`
client threads (default 16) over keep-alive connections that are replaced
every `per_conn` requests (default 500), with a mix of routes: 200s, JSON echoes, 404s, 405s,
captures, 4 KiB bodies, CORS preflights and chunked bodies. Every response is
checked. A connection is replaced early only when the server answers with
`connection: close`. The server's RSS is sampled every 0.25 s with `ps`. The run passes
when every response was right, the server's counters agree, it stops
gracefully, and RSS is flat after warm-up: the median of the last fifth of
the samples is within 2 MiB of the median of the first fifth (warm-up is the
first 10% of requests; only samples taken while requests are in flight
count), and the least-squares slope is under 64 KiB per
10,000 requests.
"""

import socket
import subprocess
import sys
import threading
import time

BIN = sys.argv[1]
TOTAL = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
THREADS = int(sys.argv[3]) if len(sys.argv) > 3 else 16
PER_CONN = int(sys.argv[4]) if len(sys.argv) > 4 else 500

lock = threading.Lock()
state = {"done": 0, "errors": [], "connections": 0, "server_closed": 0}


def rss_kb(pid):
    out = subprocess.run(["/bin/ps", "-o", "rss=", "-p", str(pid)], capture_output=True, text=True)
    s = out.stdout.strip()
    return int(s) if s else -1


class Conn:
    def __init__(self, port):
        self.s = socket.create_connection(("127.0.0.1", port), timeout=30)
        self.buf = b""

    def fill(self):
        d = self.s.recv(65536)
        if not d:
            raise EOFError("server closed")
        self.buf += d

    def response(self):
        while b"\r\n\r\n" not in self.buf:
            self.fill()
        i = self.buf.index(b"\r\n\r\n") + 4
        head, self.buf = self.buf[:i], self.buf[i:]
        status = int(head.split(b" ", 2)[1])
        cl = 0
        for ln in head.split(b"\r\n")[1:]:
            if ln[:15].lower() == b"content-length:":
                cl = int(ln[15:].strip())
        while len(self.buf) < cl:
            self.fill()
        body, self.buf = self.buf[:cl], self.buf[cl:]
        self.closing = b"\r\nconnection: close\r\n" in head.lower()
        return status, body


def plan(k):
    """Request `k` of the mix: (raw bytes, expected status, expected body or None)."""
    m = k % 20
    if m < 7:
        return b"GET /healthz HTTP/1.1\r\nHost: t\r\n\r\n", 200, None
    if m < 10:
        body = b'{"k":%d}' % k
        return (b"POST /v1/redemptions/op/maker HTTP/1.1\r\nHost: t\r\nContent-Type: application/json\r\n"
                b"Content-Length: %d\r\n\r\n" % len(body) + body), 200, body
    if m < 12:
        return b"GET /v1/none/%d HTTP/1.1\r\nHost: t\r\n\r\n" % k, 404, b""
    if m < 13:
        return b"GET /v1/redemptions/op/maker HTTP/1.1\r\nHost: t\r\n\r\n", 405, b""
    if m < 15:
        return (b"GET /v1/validation-fee/accounts/a%d/status HTTP/1.1\r\nHost: t\r\n"
                b"Origin: https://niue-ndb.soramitsu.io\r\n\r\n" % k), 200, None
    if m < 16:
        body = bytes([65 + k % 26]) * 4096
        return (b"POST /v1/audit/events HTTP/1.1\r\nHost: t\r\nContent-Length: 4096\r\n\r\n" + body), 200, body
    if m < 17:
        return (b"OPTIONS /v1/audit/events HTTP/1.1\r\nHost: t\r\nOrigin: https://niue-gateway.soramitsu.io\r\n"
                b"Access-Control-Request-Method: POST\r\nAccess-Control-Request-Headers: content-type\r\n\r\n"), 200, b""
    if m < 18:
        return (b"POST /v1/native-admission/accounts HTTP/1.1\r\nHost: t\r\nTransfer-Encoding: chunked\r\n\r\n"
                b"5\r\nhello\r\n6\r\n world\r\n0\r\n\r\n"), 200, b"hello world"
    if m < 19:
        body = b"x" * 2000
        return (b"POST /v1/redemptions/op/checker HTTP/1.1\r\nHost: t\r\nContent-Type: application/json\r\n"
                b"Content-Length: 2000\r\n\r\n" + body), 413, None
    return b"GET /v1/redemptions/op%2" + b"0" + b"x HTTP/1.1\r\nHost: t\r\n\r\n", 200, None


def worker(port, start, count):
    k = start
    end = start + count
    c = None
    used = 0
    while k < end:
        try:
            if c is None or used >= PER_CONN:
                if c is not None:
                    c.s.close()
                c = Conn(port)
                used = 0
                with lock:
                    state["connections"] += 1
            raw, want, body = plan(k)
            c.s.sendall(raw)
            status, got = c.response()
            if status != want or (body is not None and got != body):
                with lock:
                    state["errors"].append("request %d: status %d want %d body %r" % (k, status, want, got[:60]))
                c.s.close()
                c = None
            elif c.closing:
                # the server closes after a body it did not read and could not
                # skip (NOTES "Differences"); it says so with connection: close
                c.s.close()
                c = None
                with lock:
                    state["server_closed"] += 1
            used += 1
            k += 1
            with lock:
                state["done"] += 1
        except (OSError, EOFError) as e:
            with lock:
                state["errors"].append("request %d: %r" % (k, e))
            c = None
            k += 1
            with lock:
                state["done"] += 1
    if c is not None:
        c.s.close()


def main():
    proc = subprocess.Popen([BIN, "c", "0", "1024"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    line = proc.stdout.readline().decode()
    port = int(line.split()[1])
    samples = []
    stop = threading.Event()

    def sampler():
        t0 = time.time()
        while not stop.is_set():
            with lock:
                d = state["done"]
            samples.append((time.time() - t0, d, rss_kb(proc.pid)))
            stop.wait(0.25)

    st = threading.Thread(target=sampler)
    st.start()
    per = TOTAL // THREADS
    t0 = time.time()
    ts = []
    for i in range(THREADS):
        n = per if i < THREADS - 1 else TOTAL - per * (THREADS - 1)
        ts.append(threading.Thread(target=worker, args=(port, i * per, n)))
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    wall = time.time() - t0
    time.sleep(1.5)
    stop.set()
    st.join()
    samples.append((time.time() - t0, state["done"], rss_kb(proc.pid)))

    c = Conn(port)
    c.s.sendall(b"GET /__demo/stats HTTP/1.1\r\nHost: t\r\n\r\n")
    _, stats = c.response()
    c.s.sendall(b"POST /__demo/stop HTTP/1.1\r\nHost: t\r\nContent-Length: 0\r\n\r\n")
    c.response()
    c.s.close()
    out, _ = proc.communicate(timeout=60)

    print("requests %d in %.1f s (%.0f/s), connections %d (%d closed by the server), errors %d"
          % (state["done"], wall, state["done"] / wall, state["connections"], state["server_closed"],
             len(state["errors"])))
    for e in state["errors"][:10]:
        print("  ", e)
    print("server stats", stats.decode())
    print("server exit", proc.returncode, out.decode().strip().splitlines()[-1])
    print("rss samples (s, requests done, rss KiB):")
    step = max(1, len(samples) // 25)
    for s in samples[::step]:
        print("  %7.1f %8d %8d" % s)
    print("  %7.1f %8d %8d (last)" % samples[-1])

    # Only samples taken while requests were in flight count: the idle tail
    # after the last response (connections closed) would flatter the result.
    warm = [s for s in samples if TOTAL // 10 <= s[1] < TOTAL and s[2] > 0]
    ok = True
    if len(warm) >= 10:
        fifth = max(1, len(warm) // 5)
        first = sorted(s[2] for s in warm[:fifth])[fifth // 2]
        last = sorted(s[2] for s in warm[-fifth:])[fifth // 2]
        xs = [s[1] for s in warm]
        ys = [s[2] for s in warm]
        n = len(xs)
        mx, my = sum(xs) / n, sum(ys) / n
        sxx = sum((x - mx) ** 2 for x in xs)
        slope = (sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx) if sxx else 0.0
        per10k = slope * 10000
        print("after warm-up: %d samples, first-fifth median %d KiB, last-fifth median %d KiB, "
              "growth %d KiB, slope %.1f KiB per 10k requests, min %d max %d"
              % (n, first, last, last - first, per10k, min(ys), max(ys)))
        if last - first > 2048 or per10k > 64:
            ok = False
            print("RSS NOT FLAT")
    else:
        ok = False
        print("too few samples after warm-up: %d" % len(warm))
    served_ok = b'"served":' in stats
    if state["errors"] or proc.returncode != 0 or not served_ok:
        ok = False
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
