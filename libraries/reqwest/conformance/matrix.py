#!/opt/homebrew/bin/python3.12
"""Loopback conformance matrix for the reqwest library.

usage: matrix.py RQC_BINARY CERT_DIR [NAME_SUBSTRING ...]

RQC_BINARY is conformance/client/target/debug/reqwest_conformance; CERT_DIR
comes from make_certs.sh (a throwaway test PKI). Every server runs in this
process on 127.0.0.1 (threads), except `openssl s_server` and Node, which run
as child processes on loopback. Each case prints its command, the client's
output and PASS or FAIL. Nothing leaves the machine.
"""
import os
import random
import select
import shutil
import socket
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse
import http.server

B = sys.argv[1]
D = sys.argv[2]
FILTERS = sys.argv[3:]
MIB = 1 << 20
RESULTS = []


def p(name):
    return os.path.join(D, name)


def pattern(n):
    return bytes((i % 26) + 97 for i in range(n))


def fnv(b):
    h = 2166136261
    for c in b:
        h = ((h ^ c) * 16777619) % 4294967296
    return h


# ---------------------------------------------------------------------------
# The client


def rqc(url, method="GET", ca="-", cert="-", key="-", limit=MIB, timeout=10000, kind="none", body=0,
        redirects=0, count=1, gap=0, tasks=0, bearer="-", header="-", connect=0, extra="-", sem=0,
        mode="one", wall=120, profile="-", idle=0, alt="-"):
    cmd = [B, mode, url, method, ca, cert, key, str(limit), str(timeout), kind, str(body), str(redirects),
           str(count), str(gap), str(tasks), bearer, header, str(connect), extra, str(sem), profile, str(idle), alt]
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, capture_output=True, timeout=wall)
        out = r.stdout.decode("latin-1") + r.stderr.decode("latin-1")
        rc = r.returncode
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode("latin-1") + "\n[killed after %ds]" % wall
        rc = -1
    return cmd, rc, out, time.monotonic() - t0


def parse(out):
    """Lines `ok i ...`, `err i ...`, `stats ...`, `conc ...` as dicts."""
    res = []
    for line in out.splitlines():
        w = line.split(" ")
        if not w:
            continue
        if w[0] in ("ok", "err"):
            d = {"tag": w[0], "i": int(w[1])}
            # key value pairs up to `url`/`body`, which take the rest
            j = 2
            while j + 1 < len(w):
                k = w[j]
                if k == "body":
                    d["body"] = " ".join(w[j + 1:])
                    break
                if k == "header":
                    # header value may contain spaces; it runs until " url "
                    rest = " ".join(w[j + 1:])
                    hv, _, tail = rest.partition(" url ")
                    d["header"] = hv
                    tw = tail.split(" body ", 1)
                    d["url"] = tw[0]
                    d["body"] = tw[1] if len(tw) > 1 else ""
                    break
                d[k] = w[j + 1]
                j += 2
            res.append(d)
        elif w[0] == "stats":
            res.append({"tag": "stats", **{w[j]: int(w[j + 1]) for j in range(1, len(w) - 1, 2)}})
        elif w[0] == "conc":
            d = {"tag": "conc"}
            for j in range(1, len(w) - 1, 2):
                d[w[j]] = int(w[j + 1])
            res.append(d)
    return res


def first(res, tag):
    for d in res:
        if d["tag"] == tag:
            return d
    return None


def items(res):
    return [d for d in res if d["tag"] in ("ok", "err")]


def case(name, fn):
    if FILTERS and not any(f in name for f in FILTERS):
        return
    print("=== " + name, flush=True)
    try:
        ok, note = fn()
    except Exception as e:  # a harness failure is a failed case
        ok, note = False, "harness exception: %r" % (e,)
    RESULTS.append((name, ok))
    print("--- %s %s%s" % ("PASS" if ok else "FAIL", name, (": " + note) if note else ""), flush=True)


def show(cmd, rc, out, dt):
    print("  $ " + " ".join(cmd))
    for line in out.splitlines()[:40]:
        print("    " + line[:300])
    print("    [exit %d, %.2fs]" % (rc, dt))


def run(**kw):
    cmd, rc, out, dt = rqc(**kw)
    show(cmd, rc, out, dt)
    return parse(out), dt, out


# ---------------------------------------------------------------------------
# In-process servers


class Req:
    def __init__(self, method, target, version, headers, conn, rest):
        self.method = method
        self.target = target
        self.version = version
        self.headers = headers  # list of (lower name, value)
        self.conn = conn
        self.buf = rest
        self.body = b""
        u = urllib.parse.urlsplit(target)
        self.path = u.path
        self.q = dict(urllib.parse.parse_qsl(u.query, keep_blank_values=True))

    def h(self, name):
        for k, v in self.headers:
            if k == name:
                return v
        return None

    def read_body(self):
        n = int(self.h("content-length") or "0")
        while len(self.buf) < n:
            chunk = self.conn.recv(65536)
            if not chunk:
                break
            self.buf += chunk
        self.body, self.buf = self.buf[:n], self.buf[n:]
        return self.body


def read_head(conn, buf):
    while b"\r\n\r\n" not in buf:
        chunk = conn.recv(65536)
        if not chunk:
            return None, buf
        buf += chunk
        if len(buf) > 4 * MIB:
            return None, buf
    head, _, rest = buf.partition(b"\r\n\r\n")
    lines = head.decode("latin-1").split("\r\n")
    method, target, version = lines[0].split(" ", 2)
    headers = []
    for line in lines[1:]:
        k, _, v = line.partition(":")
        headers.append((k.strip().lower(), v.strip()))
    return (method, target, version, headers), rest


class Server:
    """A scripted HTTP/1.1 server; `handler(server, req)` returns "keep", "close" or "drop"."""

    def __init__(self, handler, cert=None, key=None, client_ca=None, require_client=False, backlog=256,
                 check_overlap=False):
        self.handler = handler
        self.sock = socket.socket()
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind(("127.0.0.1", 0))
        self.sock.listen(backlog)
        self.port = self.sock.getsockname()[1]
        self.ctx = None
        if cert:
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            ctx.minimum_version = ssl.TLSVersion.TLSv1_3
            ctx.load_cert_chain(cert, key)
            if client_ca:
                ctx.load_verify_locations(client_ca)
                ctx.verify_mode = ssl.CERT_REQUIRED if require_client else ssl.CERT_OPTIONAL
            self.ctx = ctx
        self.lock = threading.Lock()
        self.conns = 0
        self.requests = []
        self.overlap = 0
        self.inflight = 0
        self.max_inflight = 0
        self.tls_errors = []
        self.check_overlap = check_overlap
        self.stop = threading.Event()
        self.per_conn = {}
        threading.Thread(target=self.accept_loop, daemon=True).start()

    def accept_loop(self):
        while not self.stop.is_set():
            try:
                c, _ = self.sock.accept()
            except OSError:
                return
            threading.Thread(target=self.serve, args=(c,), daemon=True).start()

    def serve(self, c):
        with self.lock:
            self.conns += 1
            cid = self.conns
        try:
            if self.ctx:
                c.settimeout(30)
                try:
                    c = self.ctx.wrap_socket(c, server_side=True)
                except (ssl.SSLError, OSError) as e:
                    with self.lock:
                        self.tls_errors.append(repr(e))
                    c.close()
                    return
            c.settimeout(60)
            buf = b""
            n = 0
            while not self.stop.is_set():
                parsed, buf = read_head(c, buf)
                if parsed is None:
                    break
                req = Req(*parsed, c, buf)
                req.cid = cid
                req.index = n
                n += 1
                with self.lock:
                    self.requests.append(req)
                    self.inflight += 1
                    self.max_inflight = max(self.max_inflight, self.inflight)
                try:
                    verdict = self.handler(self, req)
                finally:
                    with self.lock:
                        self.inflight -= 1
                buf = req.buf
                if verdict != "keep":
                    break
        except (OSError, ssl.SSLError) as e:
            with self.lock:
                self.tls_errors.append(repr(e))
        finally:
            try:
                c.close()
            except OSError:
                pass

    def overlapped(self, req):
        """Whether bytes of another request already wait on this connection."""
        if req.buf:
            return True
        c = req.conn
        if isinstance(c, ssl.SSLSocket) and c.pending():
            return True
        r, _, _ = select.select([c], [], [], 0)
        return bool(r)

    def close(self):
        self.stop.set()
        try:
            self.sock.close()
        except OSError:
            pass


def respond(req, status, reason, headers, body=b"", close=False):
    lines = ["HTTP/1.1 %d %s" % (status, reason)] + ["%s: %s" % kv for kv in headers]
    if close:
        lines.append("connection: close")
    req.conn.sendall(("\r\n".join(lines) + "\r\n\r\n").encode("latin-1") + body)


def lingering_close(req):
    try:
        req.conn.shutdown(socket.SHUT_WR) if not isinstance(req.conn, ssl.SSLSocket) else None
    except OSError:
        pass
    end = time.time() + 5
    req.conn.settimeout(0.5)
    while time.time() < end:
        try:
            if not req.conn.recv(1 << 20):
                break
        except (socket.timeout, OSError, ssl.SSLError):
            break


def app(server, req):
    """The default application: dispatch on the path."""
    q = req.q
    path = req.path
    if path in ("/len", "/slow", "/echo", "/closeafter", "/dropnext"):
        req.read_body()
    if path == "/len":
        n = int(q.get("n", "0"))
        body = pattern(n) if req.method != "HEAD" else b""
        close = q.get("ka") == "0"
        respond(req, 200, "OK", [("content-length", str(n)), ("x-test", "len %d" % n)], body, close)
        return "close" if close else "keep"
    if path == "/slow":
        time.sleep(float(q.get("ms", "5")) / 1000)
        if server.check_overlap and server.overlapped(req):
            with server.lock:
                server.overlap += 1
        n = int(q.get("n", "0"))
        respond(req, 200, "OK", [("content-length", str(n))], pattern(n))
        return "keep"
    if path == "/echo":
        respond(req, 200, "OK", [("content-length", "4"), ("content-type", "text/plain")], b"echo")
        return "keep"
    if path == "/chunked":
        req.read_body()
        n = int(q.get("n", "0"))
        c = max(1, int(q.get("c", "1000")))
        data = pattern(n)
        out = b""
        for i in range(0, n, c):
            part = data[i:i + c]
            ext = ";x=y" if (i // c) % 3 == 1 else ""
            out += b"%x%s\r\n" % (len(part), ext.encode()) + part + b"\r\n"
        out += b"0\r\n" + (b"x-trailer: t\r\n" if q.get("trailer") else b"") + b"\r\n"
        respond(req, 200, "OK", [("transfer-encoding", "chunked")], out)
        return "keep"
    if path == "/close":
        req.read_body()
        n = int(q.get("n", "0"))
        req.conn.sendall(b"HTTP/1.1 200 OK\r\ncontent-type: text/plain\r\n\r\n" + pattern(n))
        return "close"
    if path == "/status":
        req.read_body()
        s = int(q["s"])
        respond(req, s, "Status", [("x-status", str(s))])
        return "keep"
    if path == "/bighead":
        req.read_body()
        n = int(q["n"])
        respond(req, 200, "OK", [("x-big", "a" * n), ("content-length", "0")])
        return "keep"
    if path == "/manyfields":
        req.read_body()
        n = int(q["n"])
        respond(req, 200, "OK", [("x-f%d" % i, "v") for i in range(n - 1)] + [("content-length", "0")])
        return "keep"
    if path == "/interim":
        req.read_body()
        req.conn.sendall(b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\nlink: </s.css>\r\n\r\n")
        respond(req, 200, "OK", [("content-length", "2")], b"ok")
        return "keep"
    if path == "/switch":
        req.read_body()
        req.conn.sendall(b"HTTP/1.1 101 Switching Protocols\r\nupgrade: x\r\nconnection: upgrade\r\n\r\n")
        return "close"
    if path == "/clte":
        req.read_body()
        req.conn.sendall(b"HTTP/1.1 200 OK\r\ncontent-length: 3\r\ntransfer-encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n")
        return "close"
    if path == "/extra":
        # Content-Length 2 but 5 bytes: the connection must not be reused.
        req.read_body()
        req.conn.sendall(b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nokXYZ")
        return "keep"
    if path == "/redirect":
        req.read_body()
        s = int(q.get("s", "302"))
        hs = [("content-length", "0")]
        if "to" in q:
            hs.append(("location", q["to"]))
        respond(req, s, "Redirect", hs)
        return "keep"
    if path == "/redirectbody":
        req.read_body()
        respond(req, int(q.get("s", "302")), "Redirect", [("location", q["to"]), ("content-length", "5")], b"moved")
        return "keep"
    if path == "/hops":
        # /hops?n=K redirects to /hops?n=K-1 until 0, then answers 200.
        req.read_body()
        k = int(q["n"])
        if k == 0:
            respond(req, 200, "OK", [("content-length", "4")], b"done")
        else:
            respond(req, 302, "Found", [("location", "/hops?n=%d" % (k - 1)), ("content-length", "0")])
        return "keep"
    if path == "/stall":
        at = q.get("at")
        if at == "head":
            req.read_body()
            server.stop.wait(30)
            return "close"
        if at == "body":
            req.read_body()
            req.conn.sendall(b"HTTP/1.1 200 OK\r\ncontent-length: 1000\r\n\r\n0123456789")
            server.stop.wait(30)
            return "close"
        if at == "chunk":
            req.read_body()
            req.conn.sendall(b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\na\r\n01234")
            server.stop.wait(30)
            return "close"
        if at == "write":
            # Never read the body: the client's sends block once the buffers fill.
            server.stop.wait(30)
            return "close"
    if path == "/trunc":
        # The server closes before the response is complete.
        req.read_body()
        at = q.get("at")
        if at == "head":
            req.conn.sendall(b"HTTP/1.1 200 OK\r\ncontent-length: 5\r\n")
        elif at == "body":
            req.conn.sendall(b"HTTP/1.1 200 OK\r\ncontent-length: 10\r\n\r\nabc")
        elif at == "chunk":
            req.conn.sendall(b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\na\r\n01234")
        elif at == "lastchunk":
            req.conn.sendall(b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nabcde\r\n")
        return "close"  # at == "empty": nothing at all
    if path == "/bad":
        req.read_body()
        k = q.get("k")
        heads = {
            "status": b"HTTP/1.1 2x0 OK\r\ncontent-length: 0\r\n\r\n",
            "version": b"HTTP/2.0 200 OK\r\ncontent-length: 0\r\n\r\n",
            "garbage": b"garbage\r\n\r\n",
            "fieldname": b"HTTP/1.1 200 OK\r\nbad field: x\r\ncontent-length: 0\r\n\r\n",
            "fold": b"HTTP/1.1 200 OK\r\nx-a: a\r\n b\r\ncontent-length: 0\r\n\r\n",
            "cl": b"HTTP/1.1 200 OK\r\ncontent-length: 1x\r\n\r\nab",
            "dupcl": b"HTTP/1.1 200 OK\r\ncontent-length: 3\r\ncontent-length: 4\r\n\r\nabcd",
            "lf": b"HTTP/1.1 200 OK\ncontent-length: 0\n\n",
            "nul": b"HTTP/1.1 200 OK\r\nx-a: a\x00b\r\ncontent-length: 0\r\n\r\n",
            "chunksize": b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\nzz\r\nabc\r\n0\r\n\r\n",
            "chunkcrlf": b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n3\r\nabcX\r\n0\r\n\r\n",
            "te": b"HTTP/1.1 200 OK\r\ntransfer-encoding: gzip\r\n\r\nabc",
        }
        req.conn.sendall(heads[k])
        return "close"
    if path == "/early":
        # Answer before reading the body, then close gracefully.
        respond(req, 413, "Payload Too Large", [("content-length", "4")], b"nope", close=True)
        lingering_close(req)
        return "close"
    if path == "/closeafter":
        respond(req, 200, "OK", [("content-length", "2")], b"ok")
        return "close"  # closed without `connection: close`
    if path == "/dropnext":
        if req.index == 0:
            respond(req, 200, "OK", [("content-length", "2")], b"ok")
            return "keep"
        return "drop"  # read the request, close without answering
    respond(req, 404, "Not Found", [("content-length", "0")])
    return "keep"


def last(server, path=None):
    with server.lock:
        rs = [r for r in server.requests if path is None or r.path == path]
    return rs[-1] if rs else None


def wait_port(port, seconds=15):
    end = time.time() + seconds
    while time.time() < end:
        try:
            socket.create_connection(("127.0.0.1", port), timeout=0.5).close()
            return True
        except OSError:
            time.sleep(0.05)
    return False


def free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    port = s.getsockname()[1]
    s.close()
    return port


# ---------------------------------------------------------------------------
# Expectations


def expect_ok(res, status=200, length=None, data=None):
    it = items(res)
    if not it or it[0]["tag"] != "ok":
        return False, "expected ok"
    d = it[0]
    if int(d["status"]) != status:
        return False, "status %s" % d["status"]
    if length is not None and int(d["len"]) != length:
        return False, "len %s" % d["len"]
    if data is not None and int(d["fnv"]) != fnv(data):
        return False, "body hash differs"
    return True, ""


def expect_err(res, kind, phase=None, status=None):
    it = items(res)
    if not it or it[0]["tag"] != "err":
        return False, "expected err"
    d = it[0]
    if d["kind"] != kind:
        return False, "kind %s" % d["kind"]
    if phase is not None and int(d["phase"]) != phase:
        return False, "phase %s" % d["phase"]
    if status is not None and int(d["status"]) not in (status if isinstance(status, tuple) else (status,)):
        return False, "status %s" % d["status"]
    return True, ""


def both(*rs):
    for ok, note in rs:
        if not ok:
            return ok, note
    return True, ""


def timed(dt, lo, hi):
    return (lo <= dt <= hi), "elapsed %.2fs, expected %.1f..%.1f" % (dt, lo, hi)


# ---------------------------------------------------------------------------
# Cases


def plain_cases(srv):
    base = "http://127.0.0.1:%d" % srv.port

    def c_plain():
        res, _, _ = run(url=base + "/len?n=13", header="x-test")
        d = items(res)[0] if items(res) else {}
        return both(expect_ok(res, 200, 13, pattern(13)), (d.get("header") == "len 13", "header %r" % d.get("header")))
    case("plain http GET, Content-Length, header lookup", c_plain)

    def c_shape():
        res, _, _ = run(url=base + "/echo?q=1", bearer="tok123")
        r = last(srv, "/echo")
        names = [k for k, _ in r.headers]
        good = (r.method == "GET" and r.target == "/echo?q=1" and r.version == "HTTP/1.1"
                and r.h("authorization") == "Bearer tok123" and r.h("accept") == "*/*"
                and r.h("host") == "127.0.0.1:%d" % srv.port and r.h("content-length") is None
                and r.h("user-agent") is None and names.index("accept") < names.index("host"))
        print("    server saw: %s %s %s %r" % (r.method, r.target, r.version, r.headers))
        return both(expect_ok(res, 200, 4), (good, "request shape"))
    case("request shape: line, bearer, accept */*, host, no content-length for GET", c_shape)

    def c_json():
        res, _, _ = run(url=base + "/echo", method="POST", kind="json", body=40)
        r = last(srv, "/echo")
        want = b'{"d":"' + pattern(40) + b'"}'
        print("    server saw: %r body %r" % (r.headers, r.body))
        return both(expect_ok(res, 200, 4), (r.body == want and r.h("content-type") == "application/json"
                                              and r.h("content-length") == str(len(want)), "json request"))
    case("POST json body: content-type application/json, content-length", c_json)

    def c_form():
        res, _, _ = run(url=base + "/echo", method="POST", kind="form", body=5)
        r = last(srv, "/echo")
        print("    server saw: %r body %r" % (r.headers, r.body))
        return both(expect_ok(res, 200, 4), (r.body == b"d=abcde&x+y=1%262" and
                                              r.h("content-type") == "application/x-www-form-urlencoded", "form request"))
    case("POST form body: urlencoded pairs and content-type", c_form)

    def c_large_post():
        res, _, _ = run(url=base + "/echo", method="PUT", kind="raw", body=3 * MIB + 17)
        r = last(srv, "/echo")
        return both(expect_ok(res, 200, 4), (r.body == pattern(3 * MIB + 17), "large body arrived intact"))
    case("PUT 3 MiB raw body written in pieces", c_large_post)

    for name, path, n, lim, good in [
        ("Content-Length body at the limit", "/len?n=%d", 100000, 100000, True),
        ("Content-Length body one over the limit -> limit", "/len?n=%d", 100001, 100000, False),
        ("chunked body (extensions, trailer) at the limit", "/chunked?trailer=1&c=777&n=%d", 100000, 100000, True),
        ("chunked body one over the limit -> limit", "/chunked?c=777&n=%d", 100001, 100000, False),
        ("chunked body with many 1-byte chunks", "/chunked?c=1&n=%d", 5000, 5000, True),
        ("close-delimited body at the limit", "/close?n=%d", 50000, 50000, True),
        ("close-delimited body one over the limit -> limit", "/close?n=%d", 50001, 50000, False),
        ("empty body with limit 0", "/len?n=%d", 0, 0, True),
    ]:
        def c(path=path, n=n, lim=lim, good=good):
            res, _, _ = run(url=base + (path % n), limit=lim)
            if good:
                return expect_ok(res, 200, n, pattern(n))
            return expect_err(res, "limit", 5, -25)
        case("framing: " + name, c)

    def c_nobody():
        out = []
        for s in (204, 304):
            res, _, _ = run(url=base + "/status?s=%d" % s, count=2)
            it = items(res)
            out.append((len(it) == 2 and all(d["tag"] == "ok" and d["status"] == str(s) and d["len"] == "0" for d in it)
                        and it[1]["reused"] == "true", "status %d" % s))
        return both(*out)
    case("framing: 204 and 304 have no body and keep the connection", c_nobody)

    def c_head():
        res, _, _ = run(url=base + "/len?n=500", method="HEAD", count=2, header="content-length")
        it = items(res)
        return (len(it) == 2 and all(d["tag"] == "ok" and d["len"] == "0" and d.get("header") == "500" for d in it)
                and it[1]["reused"] == "true"), "HEAD"
    case("framing: HEAD reads no body despite Content-Length, connection reused", c_head)

    def c_interim():
        res, _, _ = run(url=base + "/interim")
        return expect_ok(res, 200, 2)
    case("interim 100 and 103 responses are skipped", c_interim)

    def c_switch():
        res, _, _ = run(url=base + "/switch")
        return expect_err(res, "protocol", 4, -92)
    case("101 Switching Protocols is refused", c_switch)

    def c_clte():
        res, _, _ = run(url=base + "/clte")
        return expect_err(res, "protocol", 4, -24)
    case("Content-Length with Transfer-Encoding is refused", c_clte)

    def c_extra():
        res, _, _ = run(url=base + "/extra", count=2)
        it = items(res)
        st = first(res, "stats")
        return (len(it) == 2 and it[0]["tag"] == "ok" and it[1]["tag"] == "ok" and it[1]["reused"] == "false"
                and st["opened"] == 2), "bytes after the body: not reused"
    case("bytes after the message: connection not reused", c_extra)

    def c_bighead():
        res, _, _ = run(url=base + "/bighead?n=500000")
        return expect_err(res, "limit", 4, -1)
    case("response head over 417792 bytes -> limit", c_bighead)

    def c_head_ok():
        res, _, _ = run(url=base + "/bighead?n=300000")
        return expect_ok(res, 200, 0)
    case("response head of 300000 bytes is accepted", c_head_ok)

    def c_fields():
        a, _, _ = run(url=base + "/manyfields?n=100")
        b, _, _ = run(url=base + "/manyfields?n=101")
        return both(expect_ok(a, 200, 0), expect_err(b, "limit", 4, -3))
    case("100 response fields accepted, 101 -> limit", c_fields)

    for at, phase in [("empty", 4), ("head", 4), ("body", 5), ("chunk", 5), ("lastchunk", 5)]:
        def c(at=at, phase=phase):
            res, _, _ = run(url=base + "/trunc?at=" + at)
            d = items(res)[0] if items(res) else {}
            return both(expect_err(res, "protocol", phase, -90), (d.get("sent") == "true", "sent"))
        case("truncated response (%s) -> protocol error, end of stream" % at, c)

    for k, phase in [("status", 4), ("version", 4), ("garbage", 4), ("fieldname", 4), ("fold", 4), ("cl", 4),
                     ("dupcl", 4), ("lf", 4), ("nul", 4), ("chunksize", 5), ("chunkcrlf", 5), ("te", 4)]:
        def c(k=k, phase=phase):
            res, _, _ = run(url=base + "/bad?k=" + k)
            it = items(res)
            ok = bool(it) and it[0]["tag"] == "err" and it[0]["kind"] == "protocol" and int(it[0]["phase"]) == phase \
                and int(it[0]["status"]) < 0
            return ok, "malformed %s" % k
        case("malformed response (%s) -> protocol error" % k, c)


def pool_cases(srv):
    base = "http://127.0.0.1:%d" % srv.port

    def c_reuse():
        res, _, _ = run(url=base + "/len?n=10", count=3)
        it = items(res)
        st = first(res, "stats")
        return ([d["reused"] for d in it] == ["false", "true", "true"] and st["opened"] == 1 and st["reused"] == 2
                and st["returned"] == 3 and st["idle"] == 1), "reuse"
    case("pool: three requests share one connection", c_reuse)

    def c_close_hdr():
        res, _, _ = run(url=base + "/len?n=10&ka=0", count=2)
        it = items(res)
        st = first(res, "stats")
        return ([d["reused"] for d in it] == ["false", "false"] and st["opened"] == 2 and st["closed"] == 2), "connection: close"
    case("pool: `connection: close` responses are not pooled", c_close_hdr)

    def c_closedelim():
        res, _, _ = run(url=base + "/close?n=10", count=2)
        st = first(res, "stats")
        return (st["opened"] == 2 and st["returned"] == 0), "close-delimited"
    case("pool: close-delimited responses are not pooled", c_closedelim)

    def c_stale():
        res, _, _ = run(url=base + "/closeafter", count=2, gap=300)
        it = items(res)
        st = first(res, "stats")
        return (len(it) == 2 and all(d["tag"] == "ok" for d in it) and it[1]["reused"] == "false"
                and st["stale"] == 1 and st["opened"] == 2 and st["retried"] == 0), "stale pooled connection replaced"
    case("pool: server closed the idle connection -> detected at checkout, new connection", c_stale)

    def c_dropnext():
        res, _, _ = run(url=base + "/dropnext", count=2, gap=100)
        it = items(res)
        st = first(res, "stats")
        ok2 = len(it) == 2 and it[0]["tag"] == "ok" and it[1]["tag"] == "err" and it[1]["kind"] == "protocol" \
            and it[1]["status"] == "-90" and it[1]["sent"] == "true"
        return (ok2 and st["retried"] == 0), "request reached the server: not retried"
    case("pool: connection closed after the request was written -> error, never retried", c_dropnext)

    def c_conc():
        srv.overlap = 0
        srv.check_overlap = True
        with srv.lock:
            before = len(srv.requests)
        res, dt, _ = run(url=base + "/slow?n=1000&ms=3", mode="conc", tasks=64, count=20, wall=600)
        srv.check_overlap = False
        c = first(res, "conc")
        st = first(res, "stats")
        with srv.lock:
            seen = len(srv.requests) - before
        print("    server: requests %d overlap %d max in flight %d" % (seen, srv.overlap, srv.max_inflight))
        return (c is not None and c["ok"] == 1280 and c["err"] == 0 and seen == 1280 and srv.overlap == 0
                and st["reused"] > 0), "64 callers"
    case("pool: 64 concurrent callers, one pool, no connection used by two exchanges", c_conc)

    def c_idle():
        res, _, _ = run(url=base + "/len?n=10", count=2, gap=600, idle=200)
        it = items(res)
        st = first(res, "stats")
        return (len(it) == 2 and all(d["tag"] == "ok" for d in it) and it[1]["reused"] == "false"
                and st["stale"] == 1 and st["opened"] == 2), "idle connection older than the idle timeout closed"
    case("pool: idle timeout (200 ms): an expired idle connection is closed at checkout", c_idle)

    def c_idle_fresh():
        res, _, _ = run(url=base + "/len?n=10", count=2, gap=50, idle=5000)
        it = items(res)
        return (len(it) == 2 and it[1]["reused"] == "true"), "reused within the idle timeout"
    case("pool: within the idle timeout the connection is reused", c_idle_fresh)

    # The driver runs with max_handles = 512 (conformance/client/Kamotsu.toml):
    # a handle leaked per connection would exhaust the table within 1500
    # connections. (Kept well below the 16,384 ephemeral ports of macOS, which
    # a few thousand loopback connections in TIME_WAIT would use up.)
    for name, path, kind in [("closing responses", "/len?n=10&ka=0", "ok"),
                             ("truncated responses", "/trunc?at=body", "err")]:
        def c(path=path, kind=kind):
            res, dt, _ = run(url=base + path, count=1500, wall=600)
            it = items(res)
            st = first(res, "stats")
            odd = [d for d in it if d["tag"] != kind or (kind == "err" and d["kind"] != "protocol")]
            good = len(it) == 1500 and not odd
            return (good and st is not None and st["opened"] == 1500 and st["idle"] == 0), \
                "1500 connections, max_handles 512 (%.1fs); %d unexpected, first %r" % (dt, len(odd), odd[:1])
        case("handles: 1500 sequential connections (%s) within 512 handles" % name, c)

    def c_sem():
        srv.max_inflight = 0
        res, _, _ = run(url=base + "/slow?n=100&ms=5", mode="conc", tasks=64, count=5, sem=8, wall=600)
        c = first(res, "conc")
        print("    server: max in flight %d" % srv.max_inflight)
        return (c is not None and c["ok"] == 320 and srv.max_inflight <= 8), "semaphore bound 8"
    case("pool: callers bounded by tokio's semaphore (8 of 64 at once)", c_sem)


def redirect_cases(srv):
    base = "http://127.0.0.1:%d" % srv.port
    other = "http://localhost:%d" % srv.port
    q = urllib.parse.quote

    def c_302_post():
        res, _, _ = run(url=base + "/redirect?s=302&to=" + q("/echo"), method="POST", kind="json", body=8,
                        redirects=10, bearer="tok", extra="cookie:c=1")
        r = last(srv, "/echo")
        print("    final request: %s %s %r body %r" % (r.method, r.target, r.headers, r.body))
        good = (r.method == "GET" and r.body == b"" and r.h("content-type") is None and r.h("content-length") is None
                and r.h("authorization") == "Bearer tok" and r.h("cookie") == "c=1"
                and r.h("referer") == base + "/redirect?s=302&to=" + q("/echo"))
        d = items(res)[0]
        return both(expect_ok(res, 200, 4), (good and d["redirects"] == "1" and d["url"] == base + "/echo", "302 POST->GET"))
    case("redirect: 302 after POST -> GET without body or payload fields, same host keeps auth, referer", c_302_post)

    def c_307():
        res, _, _ = run(url=base + "/redirect?s=307&to=" + q("/echo"), method="POST", kind="json", body=8, redirects=10)
        r = last(srv, "/echo")
        return both(expect_ok(res, 200, 4), (r.method == "POST" and r.body == b'{"d":"abcdefgh"}'
                                              and r.h("content-type") == "application/json", "307 keeps"))
    case("redirect: 307 keeps method and body", c_307)

    def c_308_put():
        res, _, _ = run(url=base + "/redirect?s=308&to=" + q("/echo"), method="PUT", kind="raw", body=100, redirects=10)
        r = last(srv, "/echo")
        return both(expect_ok(res, 200, 4), (r.method == "PUT" and r.body == pattern(100), "308 keeps"))
    case("redirect: 308 keeps method and body", c_308_put)

    def c_301_put():
        res, _, _ = run(url=base + "/redirect?s=301&to=" + q("/echo"), method="PUT", kind="raw", body=10, redirects=10)
        r = last(srv, "/echo")
        return both(expect_ok(res, 200, 4), (r.method == "PUT" and r.body == pattern(10), "301 PUT keeps"))
    case("redirect: 301 after PUT keeps method and body", c_301_put)

    def c_303_head():
        res, _, _ = run(url=base + "/redirect?s=303&to=" + q("/echo"), method="HEAD", redirects=10)
        r = last(srv, "/echo")
        return both(expect_ok(res, 200, 0), (r.method == "HEAD", "303 HEAD stays HEAD"))
    case("redirect: 303 after HEAD stays HEAD", c_303_head)

    def c_303_put():
        res, _, _ = run(url=base + "/redirect?s=303&to=" + q("/echo"), method="PUT", kind="raw", body=10, redirects=10)
        r = last(srv, "/echo")
        return both(expect_ok(res, 200, 4), (r.method == "GET" and r.body == b"", "303 -> GET"))
    case("redirect: 303 after PUT -> GET", c_303_put)

    def c_cross():
        # 127.0.0.1 -> localhost -> localhost: once a hop crossed hosts the
        # sensitive fields stay dropped (reqwest re-sends them on the third
        # request; see NOTES.md).
        hop2 = other + "/redirect?s=302&to=" + q("/echo")
        res, _, _ = run(url=base + "/redirect?s=302&to=" + q(hop2), redirects=10, bearer="tok", extra="cookie:c=1")
        with srv.lock:
            hops = [r for r in srv.requests[-3:]]
        for r in hops:
            print("    hop: %s %s auth=%r cookie=%r referer=%r host=%r" % (r.method, r.target, r.h("authorization"),
                                                                        r.h("cookie"), r.h("referer"), r.h("host")))
        good = (hops[0].h("authorization") == "Bearer tok" and hops[1].h("authorization") is None
                and hops[1].h("cookie") is None and hops[2].h("authorization") is None and hops[2].h("cookie") is None
                and hops[2].h("host") == "localhost:%d" % srv.port)
        return both(expect_ok(res, 200, 4), (good, "sensitive fields dropped after a cross-host hop and stay dropped"))
    case("redirect: cross-host hop drops authorization and cookie, sticky for later hops", c_cross)

    def c_limit():
        a, _, _ = run(url=base + "/hops?n=10", redirects=10)
        b, _, _ = run(url=base + "/hops?n=11", redirects=10)
        da = items(a)[0] if items(a) else {}
        return both(expect_ok(a, 200, 4), (da.get("redirects") == "10", "10 hops"), expect_err(b, "redirect", None, -93))
    case("redirect: 10 redirects followed, the 11th is an error (Policy::limited(10))", c_limit)

    def c_none():
        res, _, _ = run(url=base + "/redirect?s=302&to=" + q("/echo"), redirects=0, header="location")
        d = items(res)[0] if items(res) else {}
        return both(expect_ok(res, 302, 0), (d.get("header") == "/echo", "location returned"))
    case("redirect: limit 0 (Policy::none) returns the 302", c_none)

    def c_noloc():
        res, _, _ = run(url=base + "/redirect?s=302", redirects=10)
        return expect_ok(res, 302, 0)
    case("redirect: 302 without Location is returned", c_noloc)

    def c_relative():
        res, _, _ = run(url=base + "/redirect?s=302&to=" + q("echo"), redirects=10)
        return expect_err(res, "redirect", None, -94)
    case("redirect: relative-path Location is refused (documented difference)", c_relative)

    def c_scheme():
        res, _, _ = run(url=base + "/redirect?s=302&to=" + q("ftp://127.0.0.1/x"), redirects=10)
        return expect_err(res, "redirect", None, -94)
    case("redirect: non-http(s) Location is an error", c_scheme)

    def c_body_skip():
        res, _, _ = run(url=base + "/redirectbody?s=302&to=" + q("/len?n=3"), redirects=10, count=2)
        it = items(res)
        return (len(it) == 2 and all(d["tag"] == "ok" and d["len"] == "3" for d in it)), "redirect body skipped"
    case("redirect: a redirect's body is not read; chain completes", c_body_skip)


def timeout_cases(srv):
    base = "http://127.0.0.1:%d" % srv.port

    def c_head():
        res, dt, _ = run(url=base + "/stall?at=head", timeout=1000)
        return both(expect_err(res, "timeout", 4), timed(dt, 0.95, 6))
    case("timeout: server stalls before the response head", c_head)

    def c_body():
        res, dt, _ = run(url=base + "/stall?at=body", timeout=1000)
        return both(expect_err(res, "timeout", 5), timed(dt, 0.95, 6))
    case("timeout: server stalls inside a Content-Length body", c_body)

    def c_chunk():
        res, dt, _ = run(url=base + "/stall?at=chunk", timeout=1000)
        return both(expect_err(res, "timeout", 5), timed(dt, 0.95, 6))
    case("timeout: server stalls inside a chunk", c_chunk)

    def c_write():
        res, dt, _ = run(url=base + "/stall?at=write", method="POST", kind="raw", body=60 * MIB, limit=16, timeout=1500)
        return both(expect_err(res, "timeout", 3), timed(dt, 1.4, 8))
    case("timeout: server stops reading while the body is written", c_write)

    # A connect that is never answered, on the loopback interface: macOS routes
    # 127.0.0.0/8 to lo0 but answers only 127.0.0.1, so a SYN to 127.0.0.2 is
    # dropped. (A full accept queue does not work here: macOS resets overflow
    # connections, and treats a backlog of 0 as the system default. On Linux
    # all of 127/8 is local and this case would see a refusal instead.)
    def blackhole_ok():
        s = socket.socket()
        s.settimeout(0.3)
        try:
            s.connect(("127.0.0.2", 9))
            return False
        except socket.timeout:
            return True
        except OSError:
            return False
        finally:
            s.close()

    def c_connect():
        if not blackhole_ok():
            return False, "127.0.0.2 does not drop SYNs on this host; case not applicable"
        res, dt, _ = run(url="http://127.0.0.2:9/", timeout=1000)
        return both(expect_err(res, "timeout", 1), timed(dt, 0.95, 6))
    case("timeout: connect never answered (127.0.0.2 on lo0), total timeout 1 s", c_connect)

    def c_connect_timeout():
        if not blackhole_ok():
            return False, "127.0.0.2 does not drop SYNs on this host; case not applicable"
        res, dt, _ = run(url="http://127.0.0.2:9/", timeout=10000, connect=500)
        return both(expect_err(res, "timeout", 1), timed(dt, 0.45, 5))
    case("timeout: connect_timeout (500 ms) shorter than the total timeout", c_connect_timeout)

    def c_profile_connect():
        if not blackhole_ok():
            return False, "127.0.0.2 does not drop SYNs on this host; case not applicable"
        res, dt, _ = run(url="http://127.0.0.2:9/", profile="fi_time_anchor")
        return both(expect_err(res, "timeout", 1), timed(dt, 0.45, 5))
    case("profile fi_time_anchor: connect_timeout 500 ms", c_profile_connect)

    def c_tls():
        # TCP accepted, ClientHello never answered.
        ls = socket.socket()
        ls.bind(("127.0.0.1", 0))
        ls.listen(8)
        port = ls.getsockname()[1]
        held = []
        stop = threading.Event()

        def acc():
            while not stop.is_set():
                try:
                    c, _ = ls.accept()
                    held.append(c)
                except OSError:
                    return
        threading.Thread(target=acc, daemon=True).start()
        try:
            res, dt, _ = run(url="https://localhost:%d/" % port, ca=p("ca.pem"), timeout=1000)
        finally:
            stop.set()
            ls.close()
            for c in held:
                c.close()
        return both(expect_err(res, "timeout", 2), timed(dt, 0.95, 6))
    case("timeout: TLS handshake never answered", c_tls)

    def c_refused():
        port = free_port()
        res, _, _ = run(url="http://127.0.0.1:%d/" % port, timeout=2000)
        return expect_err(res, "connect", 1, (-61, -111))
    case("connect refused -> connect error", c_refused)

    def c_early():
        res, _, _ = run(url=base + "/early", method="POST", kind="raw", body=8 * MIB, limit=64, timeout=10000)
        d = items(res)[0] if items(res) else {}
        r = last(srv, "/early")
        return both(expect_ok(res, 413, 4), (d.get("body") == "nope", "early response body"))
    case("early response: server answers 413 before reading the body", c_early)

    def c_profile_anchor():
        res, dt, _ = run(url=base + "/stall?at=head", profile="fi_time_anchor", timeout=0)
        return both(expect_err(res, "timeout", 4), timed(dt, 1.9, 7))
    case("profile fi_time_anchor: one 2 s deadline for the exchange", c_profile_anchor)

    def c_profile_http():
        res, _, _ = run(url=base + "/redirect?s=302&to=" + urllib.parse.quote("/echo"), profile="fi_http")
        d = items(res)[0] if items(res) else {}
        return both(expect_ok(res, 200, 4), (d.get("redirects") == "1", "followed"))
    case("profile fi_http: follows redirects (Policy::limited(10))", c_profile_http)

    def c_default_no_redirect():
        res, _, _ = run(url=base + "/redirect?s=307&to=" + urllib.parse.quote("/echo"), profile="default",
                        redirects=10)
        return expect_ok(res, 307, 0)
    case("default configuration follows no redirect", c_default_no_redirect)


def rawtls(host, port, ca=None):
    cmd = [B, "rawtls", host, str(port), ca or p("ca.pem")]
    t0 = time.monotonic()
    r = subprocess.run(cmd, capture_output=True, timeout=60)
    out = r.stdout.decode("latin-1") + r.stderr.decode("latin-1")
    show(cmd, r.returncode, out, time.monotonic() - t0)
    return out


def tls_cases():
    good = Server(app, cert=p("server.pem"), key=p("server.key"))
    wrong = Server(app, cert=p("wrong.pem"), key=p("wrong.key"))
    expired = Server(app, cert=p("expired.pem"), key=p("expired.key"))
    mtls = Server(app, cert=p("server.pem"), key=p("server.key"), client_ca=p("ca.pem"), require_client=True)
    cnonly = Server(app, cert=p("cnonly.pem"), key=p("cnonly.key"))
    wild = Server(app, cert=p("wild.pem"), key=p("wild.key"))
    partial = Server(app, cert=p("partial.pem"), key=p("partial.key"))
    trailing = Server(app, cert=p("trailing.pem"), key=p("trailing.key"))
    try:
        def c_name():
            res, _, _ = run(url="https://localhost:%d/len?n=5" % good.port, ca=p("ca.pem"), count=2)
            it = items(res)
            return both(expect_ok(res, 200, 5, pattern(5)), (len(it) == 2 and it[1]["reused"] == "true", "TLS reuse"))
        case("tls: private CA, DNS name verified, connection reused", c_name)

        def c_ip():
            res, _, _ = run(url="https://127.0.0.1:%d/len?n=5" % good.port, ca=p("ca.pem"))
            return expect_ok(res, 200, 5)
        case("tls: private CA, IP address SAN verified", c_ip)

        def c_wrong_name():
            res, _, _ = run(url="https://localhost:%d/len?n=5" % wrong.port, ca=p("ca.pem"))
            return expect_err(res, "tls", 2)
        case("tls: certificate for another name fails closed", c_wrong_name)

        def c_wrong_ca():
            res, _, _ = run(url="https://localhost:%d/len?n=5" % good.port, ca=p("other-ca.pem"))
            return expect_err(res, "tls", 2)
        case("tls: certificate from an untrusted CA fails closed", c_wrong_ca)

        def c_expired():
            res, _, _ = run(url="https://localhost:%d/len?n=5" % expired.port, ca=p("ca.pem"))
            return expect_err(res, "tls", 2)
        case("tls: expired certificate fails closed", c_expired)

        def c_empty_roots():
            before = good.conns
            cmd, rc, out, dt = rqc(url="https://localhost:%d/len?n=5" % good.port, ca=p("empty.pem"))
            show(cmd, rc, out, dt)
            return ("config err" in out and "kind invalid" in out and "status -81" in out
                    and good.conns == before), "empty trust list refused before any connection"
        case("tls: empty trust list refused at configuration (no fallback to the host store)", c_empty_roots)

        def c_plain_https():
            before = good.conns
            res, _, _ = run(url="https://localhost:%d/len?n=5" % good.port, ca="-")
            return both(expect_err(res, "invalid", 0, -99), (good.conns == before, "no connection made"))
        case("tls: a plain-http client refuses https before connecting", c_plain_https)

        def c_cnonly():
            res, _, _ = run(url="https://localhost:%d/len?n=5" % cnonly.port, ca=p("ca.pem"))
            return expect_err(res, "tls", 2, -85)
        case("tls: certificate whose only name is the subject CN is refused (webpki; OpenSSL accepts)", c_cnonly)

        def c_cnonly_many():
            res, dt, _ = run(url="https://localhost:%d/len?n=5" % cnonly.port, ca=p("ca.pem"), count=1500, wall=900)
            it = items(res)
            odd = [d for d in it if not (d["tag"] == "err" and d["kind"] == "tls" and d["status"] == "-85")]
            st = first(res, "stats")
            return (len(it) == 1500 and not odd and st is not None and st["opened"] == 0), \
                "1500 refusals after the handshake, max_handles 512 (%.1fs); %d unexpected, first %r" % (dt, len(odd), odd[:1])
        case("handles: 1500 TLS connections refused by the name check within 512 handles", c_cnonly_many)

        def c_cnonly_ip():
            res, _, _ = run(url="https://127.0.0.1:%d/len?n=5" % cnonly.port, ca=p("ca.pem"))
            return expect_err(res, "tls", 2)
        case("tls: CN-only certificate and an IP URL is refused", c_cnonly_ip)

        def c_partial():
            res, _, _ = run(url="https://foo.a.localhost:%d/len?n=5" % partial.port, ca=p("ca.pem"))
            return expect_err(res, "tls", 2, -85)
        case("tls: partial wildcard f*.a.localhost refused for foo.a.localhost (webpki; OpenSSL accepts)", c_partial)

        def c_dot_host():
            before = good.conns
            res, _, _ = run(url="https://localhost.:%d/len?n=5" % good.port, ca=p("ca.pem"))
            return both(expect_err(res, "invalid", 0, -98), (good.conns == before, "no connection made"))
        case("tls: trailing-dot host localhost.: the url layer refuses it (-98) before connecting (rustls accepts it)",
             c_dot_host)

        def c_dot_raw():
            out = rawtls("localhost.", good.port)
            return (("upgrade err kind 3 status -100" in out and "close after err -9" in out),
                    "below url: tokio's tls_client_handle answers HOST -100 from OpenSSL's host check; handle already closed")
        case("tls: trailing-dot host one layer down: OpenSSL in the host refuses localhost. (-100), tokio's names would accept it",
             c_dot_raw)

        def c_raw_ok():
            out = rawtls("localhost", good.port)
            return (("upgrade ok same_handle true" in out and "close 0" in out and "close again -9" in out),
                    "Ok returns the same handle, which the caller then owns")
        case("ownership: tls_client_handle Ok returns the same handle; one close 0, a second close -9", c_raw_ok)

        for label, srv, want in [("CN-only leaf (tokio's name check)", cnonly, "upgrade err kind 3 status 0"),
                                 ("expired leaf (OpenSSL)", expired, "upgrade err kind 3 status -100"),
                                 ("empty trust list (refused before the handshake)", None, "upgrade err kind 4 status -22")]:
            def c_raw_err(srv=srv, want=want):
                if srv is None:
                    out = rawtls("localhost", good.port, ca=p("empty.pem"))
                else:
                    out = rawtls("localhost", srv.port)
                return (want in out and "close after err -9" in out), "after Err the handle is already closed: close answers -9"
            case("ownership: after a refused upgrade, %s, the handle is already closed (close -9)" % label, c_raw_err)

        for label, srv, url, want in [
                ("name refusal", cnonly, "https://localhost:%d/len?n=5", ("tls", 2, -85)),
                ("OpenSSL refusal (expired)", expired, "https://localhost:%d/len?n=5", ("tls", 2, None)),
                ("untrusted CA", None, None, ("tls", 2, None)),
                ("host refused before connecting", None, "https://-a.localhost:%d/len?n=5", ("invalid", 0, -88))]:
            def c_reuse(srv=srv, url=url, want=want, label=label):
                if url is None:
                    other = Server(app, cert=p("rogue.pem"), key=p("rogue.key"))
                    alt = "https://localhost:%d/len?n=5" % other.port
                else:
                    other = None
                    alt = url % (srv.port if srv is not None else good.port)
                try:
                    res, _, _ = run(url="https://localhost:%d/len?n=5" % good.port, ca=p("ca.pem"), count=5, alt=alt)
                finally:
                    if other is not None:
                        other.close()
                it = items(res)
                st = first(res, "stats")
                kind, phase, status = want
                errs_ok = all(it[i]["tag"] == "err" and it[i]["kind"] == kind and int(it[i]["phase"]) == phase
                              and (status is None or int(it[i]["status"]) == status) for i in (1, 3)) if len(it) == 5 else False
                oks = len(it) == 5 and all(it[i]["tag"] == "ok" for i in (0, 2, 4))
                reuse = oks and it[0]["reused"] == "false" and it[2]["reused"] == "true" and it[4]["reused"] == "true"
                return (errs_ok and reuse and st is not None and st["opened"] == 1 and st["reused"] == 2
                        and st["stale"] == 0), "good, %s, good, %s, good: one connection reused twice, nothing stale" % (label, label)
            case("pool: handshake failure (%s) between requests leaves the pooled connection usable" % label, c_reuse)

        def c_dot_cert():
            res, _, _ = run(url="https://localhost:%d/len?n=5" % trailing.port, ca=p("ca.pem"))
            return expect_err(res, "tls", 2)
        case("tls: certificate naming localhost. (trailing dot) refused for localhost (OpenSSL and webpki)", c_dot_cert)

        for h in ("-a.localhost", "a-.localhost"):
            def c_bad_name(h=h):
                before = good.conns
                res, _, _ = run(url="https://%s:%d/len?n=5" % (h, good.port), ca=p("ca.pem"))
                return both(expect_err(res, "invalid", 0, -88), (good.conns == before, "no connection made"))
            case("tls: host %s (not a DNS name under webpki; the url parser accepts it) refused before connecting" % h,
                 c_bad_name)

        def c_wild():
            res, _, _ = run(url="https://foo.a.localhost:%d/len?n=5" % wild.port, ca=p("ca.pem"))
            return expect_ok(res, 200, 5)
        case("tls: wildcard *.a.localhost accepted for foo.a.localhost", c_wild)

        def c_wild_apex():
            res, _, _ = run(url="https://a.localhost:%d/len?n=5" % wild.port, ca=p("ca.pem"))
            return expect_err(res, "tls", 2)
        case("tls: wildcard *.a.localhost refused for a.localhost", c_wild_apex)

        def c_wild_deep():
            res, _, _ = run(url="https://x.foo.a.localhost:%d/len?n=5" % wild.port, ca=p("ca.pem"))
            return expect_err(res, "tls", 2)
        case("tls: wildcard *.a.localhost refused for x.foo.a.localhost", c_wild_deep)

        def c_mtls_ok():
            res, _, _ = run(url="https://localhost:%d/len?n=5" % mtls.port, ca=p("ca.pem"), cert=p("client.pem"),
                            key=p("client.key"), count=2)
            it = items(res)
            return both(expect_ok(res, 200, 5), (len(it) == 2 and it[1]["reused"] == "true", "mTLS reuse"))
        case("mtls: client certificate accepted", c_mtls_ok)

        def c_mtls_missing():
            res, _, _ = run(url="https://localhost:%d/len?n=5" % mtls.port, ca=p("ca.pem"))
            print("    server: %s" % mtls.tls_errors[-1:])
            return expect_err(res, "tls", None, (-100, -71))
        case("mtls: missing client certificate is reported as a TLS error", c_mtls_missing)

        def c_mtls_rogue():
            res, _, _ = run(url="https://localhost:%d/len?n=5" % mtls.port, ca=p("ca.pem"), cert=p("rogue.pem"),
                            key=p("rogue.key"))
            print("    server: %s" % mtls.tls_errors[-1:])
            return expect_err(res, "tls", None, (-100, -71))
        case("mtls: client certificate from another CA is reported as a TLS error", c_mtls_rogue)

        def c_mismatch():
            cmd, rc, out, dt = rqc(url="https://localhost:%d/" % good.port, ca=p("ca.pem"), cert=p("client.pem"))
            show(cmd, rc, out, dt)
            return ("config err" in out and "kind invalid" in out and "-82" in out), "certificate without key refused"
        case("tls config: certificate without key refused before any connection", c_mismatch)
        def c_profile_gateway():
            res, _, _ = run(url="https://localhost:%d/redirect?s=302&to=/echo" % mtls.port, ca=p("ca.pem"),
                            cert=p("client.pem"), key=p("client.key"), profile="gateway_mtls")
            return expect_ok(res, 302, 0)
        case("profile gateway_mtls: client certificate presented, 302 returned (Policy::none)", c_profile_gateway)

        def c_profile_gateway_noid():
            cmd, rc, out, dt = rqc(url="https://localhost:%d/" % mtls.port, ca=p("ca.pem"), profile="gateway_mtls")
            show(cmd, rc, out, dt)
            return ("config err" in out and "status -82" in out), "gateway profile requires an identity"
        case("profile gateway_mtls: no client certificate refused at configuration", c_profile_gateway_noid)
    finally:
        for s in (good, wrong, expired, mtls, cnonly, wild, partial, trailing):
            s.close()


def openssl_cases():
    def s_server(extra):
        port = free_port()
        cmd = ["openssl", "s_server", "-accept", "127.0.0.1:%d" % port, "-cert", p("server.pem"), "-key",
               p("server.key"), "-www", "-naccept", "1"] + extra
        print("  $ " + " ".join(cmd))
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        if not wait_port_tls(port):
            pass
        return proc, port

    def wait_port_tls(port):
        # Probing with a TCP connect would use up -naccept 1; wait for the
        # listener by polling netstat-free: try bind.
        end = time.time() + 15
        while time.time() < end:
            s = socket.socket()
            try:
                s.bind(("127.0.0.1", port))
                s.close()
                time.sleep(0.1)
            except OSError:
                s.close()
                return True
        return False

    def finish(proc):
        try:
            out, _ = proc.communicate(timeout=10)
        except subprocess.TimeoutExpired:
            proc.kill()
            out, _ = proc.communicate()
        for line in out.decode("latin-1").splitlines()[-6:]:
            print("    s_server: " + line)

    def c_13():
        proc, port = s_server(["-tls1_3"])
        res, _, _ = run(url="https://localhost:%d/" % port, ca=p("ca.pem"), limit=MIB)
        finish(proc)
        return expect_ok(res, 200)
    case("openssl s_server -tls1_3 -www (HTTP/1.0, close-delimited)", c_13)

    def c_12():
        proc, port = s_server(["-tls1_2"])
        res, _, _ = run(url="https://localhost:%d/" % port, ca=p("ca.pem"))
        finish(proc)
        return expect_err(res, "tls", 2)
    case("openssl s_server -tls1_2 only: refused (the host offers TLS 1.3 only)", c_12)

    def c_mtls():
        proc, port = s_server(["-tls1_3", "-Verify", "1", "-CAfile", p("ca.pem")])
        res, _, _ = run(url="https://localhost:%d/" % port, ca=p("ca.pem"), cert=p("client.pem"), key=p("client.key"))
        finish(proc)
        proc2, port2 = s_server(["-tls1_3", "-Verify", "1", "-CAfile", p("ca.pem")])
        res2, _, _ = run(url="https://localhost:%d/" % port2, ca=p("ca.pem"))
        finish(proc2)
        return both(expect_ok(res, 200), expect_err(res2, "tls"))
    case("openssl s_server -Verify 1: with and without a client certificate", c_mtls)


def interop_cases():
    class H(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def do_GET(self):
            body = b"hello from http.server\n"
            self.send_response(200)
            self.send_header("content-type", "text/plain")
            self.send_header("content-length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_POST(self):
            n = int(self.headers.get("content-length", "0"))
            data = self.rfile.read(n)
            self.send_response(201)
            self.send_header("content-length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def log_message(self, *a):
            pass

    httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H)
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.minimum_version = ssl.TLSVersion.TLSv1_3
    ctx.load_cert_chain(p("server.pem"), p("server.key"))
    httpd.socket = ctx.wrap_socket(httpd.socket, server_side=True)
    threading.Thread(target=httpd.serve_forever, daemon=True).start()
    port = httpd.server_address[1]

    tmp = tempfile.mkdtemp(dir=os.path.join(os.path.dirname(D), "."))
    with open(os.path.join(tmp, "f.txt"), "wb") as f:
        f.write(pattern(7000))

    class S(http.server.SimpleHTTPRequestHandler):
        def __init__(self, *a, **k):
            super().__init__(*a, directory=tmp, **k)

        def log_message(self, *a):
            pass

    simple = http.server.ThreadingHTTPServer(("127.0.0.1", 0), S)
    simple.socket = ctx.wrap_socket(simple.socket, server_side=True)
    threading.Thread(target=simple.serve_forever, daemon=True).start()
    sport = simple.server_address[1]
    try:
        def c_py():
            res, _, _ = run(url="https://localhost:%d/x" % port, ca=p("ca.pem"), count=3)
            it = items(res)
            return both(expect_ok(res, 200, 23), ([d["reused"] for d in it] == ["false", "true", "true"], "reuse"))
        case("interop: Python http.server (HTTP/1.1) over ssl, keep-alive", c_py)

        def c_py_post():
            res, _, _ = run(url="https://localhost:%d/x" % port, method="POST", kind="raw", body=100000,
                            ca=p("ca.pem"), limit=100000)
            return expect_ok(res, 201, 100000, pattern(100000))
        case("interop: Python http.server POST 100000 bytes echoed", c_py_post)

        def c_simple():
            res, _, _ = run(url="https://localhost:%d/f.txt" % sport, ca=p("ca.pem"), count=2)
            it = items(res)
            return both(expect_ok(res, 200, 7000, pattern(7000)), (len(it) == 2 and it[1]["tag"] == "ok", "second"))
        case("interop: Python SimpleHTTPRequestHandler (HTTP/1.0) over ssl", c_simple)
    finally:
        httpd.shutdown()
        simple.shutdown()
        shutil.rmtree(tmp, ignore_errors=True)


# ---------------------------------------------------------------------------
# Server name rules (tokio's tls_names, which reqwest calls) against an independent model of webpki


def webpki_valid(h, reference, allow_wild):
    """rustls-webpki `is_valid_dns_id`, transcribed reader by reader."""
    if len(h) > 253:
        return False
    i = 0
    dots = 0
    ll = 0
    num = False
    hyph = False
    wild = allow_wild and h[:1] == b"*"
    if wild:
        if h[0:2] != b"*.":
            return False
        i = 2
        dots = 1
    while True:
        if i >= len(h):
            return False  # read_byte() at the end
        c = h[i]
        i += 1
        if c == 45:
            if ll == 0:
                return False
            num = False
            hyph = True
            ll += 1
            if ll > 63:
                return False
        elif 48 <= c <= 57:
            if ll == 0:
                num = True
            hyph = False
            ll += 1
            if ll > 63:
                return False
        elif 65 <= c <= 90 or 97 <= c <= 122 or c == 95:
            num = False
            hyph = False
            ll += 1
            if ll > 63:
                return False
        elif c == 46:
            dots += 1
            if ll == 0:
                return False
            if hyph:
                return False
            ll = 0
        else:
            return False
        if i >= len(h):
            break
    if ll == 0 and not reference:
        return False
    if hyph or num:
        return False
    if wild:
        labels = dots if ll == 0 else dots + 1
        if labels < 3:
            return False
    return True


def webpki_match(pr, rf):
    """rustls-webpki `presented_id_matches_reference_id` (an error is no match)."""
    if not webpki_valid(pr, False, True) or not webpki_valid(rf, True, False):
        return False
    pi = ri = 0
    if pr[:1] == b"*":
        pi = 1
        while True:
            if ri >= len(rf):
                return False
            if rf[ri] == 46:
                break
            ri += 1
    while True:
        if pi >= len(pr) or ri >= len(rf):
            return False
        a, b = pr[pi], rf[ri]
        pi += 1
        ri += 1
        if (a | 32 if 65 <= a <= 90 else a) != (b | 32 if 65 <= b <= 90 else b):
            return False
        if pi >= len(pr):
            if a == 46:
                return False
            break
    if ri < len(rf):
        if rf[ri] != 46:
            return False
        ri += 1
        if ri < len(rf):
            return False
    return True


LABELLED = [  # (presented, reference, webpki verdict), labelled by hand from the rules
    ("localhost", "localhost", True), ("LocalHost", "localhost", True), ("localhost", "LOCALHOST", True),
    ("*.a.localhost", "foo.a.localhost", True), ("*.a.localhost", "FOO.A.LOCALHOST", True),
    ("*.a.localhost", "a.localhost", False), ("*.a.localhost", "x.y.a.localhost", False),
    ("f*.a.localhost", "foo.a.localhost", False), ("*f.a.localhost", "xf.a.localhost", False),
    ("a*b.test", "acb.test", False), ("**.a.test", "x.a.test", False), ("a.*.localhost", "a.b.localhost", False),
    ("*.localhost", "foo.localhost", False), ("*.example.test", "foo.example.test", True),
    ("*.a.test", "*.a.test", False), ("*", "a", False), ("*.", "a.", False),
    ("example.test", "example.test.", True), ("example.test.", "example.test", False),
    ("a.test", "a.test..", False), ("exa_mple.test", "exa_mple.test", True), ("-a.test", "-a.test", False),
    ("a-.test", "a-.test", False), ("a-b.test", "a-b.test", True), ("a.123", "a.123", False),
    ("123.test", "123.test", True), ("a..test", "a..test", False), ("", "a", False), ("a", "", False),
    ("xn--abc.test", "xn--abc.test", True), ("a b.test", "a b.test", False), ("one.test", "two.test", False),
    ("a" * 63 + ".test", "a" * 63 + ".test", True), ("a" * 64 + ".test", "a" * 64 + ".test", False),
    (".".join(["a" * 63] * 3) + "." + "a" * 61, ".".join(["a" * 63] * 3) + "." + "a" * 61, True),
    (".".join(["a" * 63] * 3) + "." + "a" * 62, ".".join(["a" * 63] * 3) + "." + "a" * 62, False),
    ("127.0.0.1", "127.0.0.1", False), ("test", "test", True), ("*.b.c", "a.b.c", True),
]


def der(tag, content):
    n = len(content)
    if n < 128:
        ln = bytes([n])
    elif n < 256:
        ln = bytes([0x81, n])
    elif n < 65536:
        ln = bytes([0x82, n >> 8, n & 255])
    else:
        ln = bytes([0x83, n >> 16, (n >> 8) & 255, n & 255])
    return bytes([tag]) + ln + content


SAN_OID = der(6, b"\x55\x1d\x11")
TBS_PREFIX = (der(0xA0, der(2, b"\x02")) + der(2, b"\x01\x02") + der(0x30, der(6, b"\x2a\x86\x48\xce\x3d\x04\x03\x02"))
              + der(0x30, der(0x31, der(0x30, der(6, b"\x55\x04\x03") + der(0x0c, b"ca"))))
              + der(0x30, der(0x17, b"260101000000Z") + der(0x17, b"270101000000Z"))
              + der(0x30, der(0x31, der(0x30, der(6, b"\x55\x04\x03") + der(0x0c, b"localhost"))))
              + der(0x30, der(0x30, der(6, b"\x2a\x86\x48\xce\x3d\x02\x01")) + der(3, b"\x00\x04" + b"\x01" * 64)))


def ext(oid, value, critical=False):
    return der(0x30, oid + (der(1, b"\xff") if critical else b"") + der(4, value))


def gnames(*names):
    return der(0x30, b"".join(names))


def dns(name):
    return der(0x82, name.encode())


def cert(exts):
    body = TBS_PREFIX + (der(0xA3, der(0x30, b"".join(exts))) if exts is not None else b"")
    return der(0x30, der(0x30, body) + der(0x30, der(6, b"\x2a\x86\x48\xce\x3d\x04\x03\x02")) + der(3, b"\x00" + b"\x05" * 70))


def synthetic():
    ok = cert([ext(SAN_OID, gnames(dns("a.test")))])
    bc = ext(der(6, b"\x55\x1d\x13"), der(0x30, b""))
    many = gnames(*[dns("n%d.test" % i) for i in range(60)] + [dns("a.test")])
    nonminimal = bytearray(ok)
    return [
        ("SAN with one dNSName", ok, "a.test", 0),
        ("SAN, other host", ok, "b.test", -2),
        ("SAN marked critical", cert([ext(SAN_OID, gnames(dns("a.test")), True)]), "a.test", 0),
        ("otherName, iPAddress, then dNSName", cert([ext(SAN_OID, gnames(
            der(0xA0, der(6, b"\x2b\x06\x01") + der(0xA0, der(0x0c, b"x"))), der(0x87, b"\x7f\x00\x00\x01"),
            dns("a.test")))]), "a.test", 0),
        ("rfc822Name only", cert([ext(SAN_OID, gnames(der(0x81, b"a@a.test")))]), "a.test", -2),
        ("empty and malformed dNSNames skipped", cert([ext(SAN_OID, gnames(dns(""), dns("a..test"), dns("a.test")))]),
         "a.test", 0),
        ("basicConstraints before SAN", cert([bc, ext(SAN_OID, gnames(dns("a.test")))]), "a.test", 0),
        ("no extensions", cert(None), "a.test", -1),
        ("extensions without SAN", cert([bc]), "a.test", -1),
        ("two SAN extensions", cert([ext(SAN_OID, gnames(dns("a.test"))), ext(SAN_OID, gnames(dns("b.test")))]),
         "a.test", -4),
        ("SAN value not a SEQUENCE", cert([ext(SAN_OID, der(4, b"x"))]), "a.test", -3),
        ("61 names, long-form lengths, match last", cert([ext(SAN_OID, many)]), "a.test", 0),
        ("truncated certificate", ok[:-3], "a.test", -3),
        ("non-minimal length", bytes([0x30, 0x81, 0x05]) + b"\x30\x03\x02\x01\x00", "a.test", -3),
        ("high tag number", bytes([0x30, 0x04, 0x1f, 0x81, 0x01, 0x00]), "a.test", -3),
        ("empty input", b"", "a.test", -3),
        ("SAN for the CN-only subject's name but CN ignored", cert([ext(SAN_OID, gnames(dns("other.test")))]),
         "localhost", -2),
        # Cases where rustls-webpki and tokio's tls_names differ or could
        # differ (compared against the former rq_names on 2026-12-19).
        ("malformed GeneralName after the match (webpki accepts: it stops at the first match)",
         cert([ext(SAN_OID, der(0x30, dns("a.test") + bytes([0x82, 0x05, 0x61])))]), "a.test", -3),
        ("non-minimal length in a GeneralName after the match (webpki accepts)",
         cert([ext(SAN_OID, der(0x30, dns("a.test") + bytes([0x82, 0x81, 0x03]) + b"b.t"))]), "a.test", -3),
        ("malformed GeneralName before the match", cert([ext(SAN_OID, der(0x30, bytes([0x82, 0x81, 0x01, 0x61]) + dns("a.test")))]),
         "a.test", -3),
        ("invalid dNSName after the match", cert([ext(SAN_OID, gnames(dns("a.test"), dns("a..b")))]), "a.test", 0),
        ("trailing-dot dNSName only", cert([ext(SAN_OID, gnames(dns("a.test.")))]), "a.test", -2),
        ("trailing-dot reference (absolute name)", ok, "a.test.", 0),
        ("two trailing dots in the reference", ok, "a.test..", -5),
        ("invalid reference before the DER is read", b"\x30\x81\x05\x30\x03\x02\x01\x00", "a..test", -5),
        ("empty reference", ok, "", -5),
        ("numeric last label reference", cert([ext(SAN_OID, gnames(dns("a.123")))]), "a.123", -5),
        ("IP literal as reference", cert([ext(SAN_OID, gnames(dns("1.2.3.4")))]), "1.2.3.4", -5),
        ("critical FALSE encoded explicitly", cert([der(0x30, SAN_OID + der(1, b"\x00") + der(4, gnames(dns("a.test"))))]),
         "a.test", 0),
        ("bytes after the OCTET STRING in the extension", cert([der(0x30, SAN_OID + der(4, gnames(dns("a.test"))) + b"\x05\x00")]),
         "a.test", -3),
        ("bytes after the SEQUENCE in the OCTET STRING", cert([ext(SAN_OID, gnames(dns("a.test")) + b"\x05\x00")]), "a.test", -3),
        ("empty SAN sequence", cert([ext(SAN_OID, der(0x30, b""))]), "a.test", -2),
        ("upper-case wildcard SAN", cert([ext(SAN_OID, gnames(dns("*.A.TEST")))]), "x.a.test", 0),
    ]


def names_cases():
    tmp = tempfile.mkdtemp(dir=os.path.dirname(os.path.abspath(D)))
    try:
        def verdict(path, host):
            r = subprocess.run([B, "names", path, host], capture_output=True, text=True, timeout=60)
            w = r.stdout.split()
            return int(w[1]) if len(w) == 2 and w[0] == "names" else None

        def c_real():
            # tokio's codes: 0 match, -1 no SAN, -2 mismatch, -3 malformed,
            # -4 two SANs, -5 bad reference (reqwest reports -84..-88).
            rows = [("server.der", "localhost", 0), ("server.der", "LocalHost", 0), ("server.der", "localhost.", 0),
                    ("server.der", "127.0.0.1", -5), ("server.der", "-a.localhost", -5),
                    ("wrong.der", "localhost", -2), ("cnonly.der", "localhost", -1), ("cnonly.der", "localhost.", -1),
                    ("wild.der", "foo.a.localhost", 0), ("wild.der", "foo.a.localhost.", 0),
                    ("wild.der", "a.localhost", -2), ("wild.der", "x.foo.a.localhost", -2),
                    ("partial.der", "foo.a.localhost", -2), ("partial.der", "f.a.localhost", -2),
                    ("multi.der", "two.example.test", 0), ("multi.der", "one.test", 0), ("multi.der", "y.test", -2),
                    ("ipsan.der", "localhost", -2), ("trailing.der", "localhost", -2), ("trailing.der", "localhost.", -2)]
            bad = []
            for f, host, want in rows:
                got = verdict(p(f), host)
                print("    %-14s %-20s want %4d got %s" % (f, host, want, got))
                if got != want:
                    bad.append(f + " " + host)
            return not bad, ", ".join(bad)
        case("names: certificates made by openssl (CN-only, wildcard, partial wildcard, SAN shapes)", c_real)

        def c_synthetic():
            bad = []
            for i, (name, blob, host, want) in enumerate(synthetic()):
                path = os.path.join(tmp, "s%d.der" % i)
                with open(path, "wb") as f:
                    f.write(blob)
                got = verdict(path, host)
                print("    %-48s want %4d got %s" % (name, want, got))
                if got != want:
                    bad.append(name)
            return not bad, ", ".join(bad)
        case("names: synthetic DER (duplicate SAN, malformed lengths, skipped entries)", c_synthetic)

        def c_labelled():
            bad = []
            for pr, rf, want in LABELLED:
                model = webpki_match(pr.encode(), rf.encode())
                r = subprocess.run([B, "dnsid", pr or "", rf or ""], capture_output=True, text=True, timeout=60)
                got = r.stdout.strip() == "dnsid true"
                if got != want or model != want:
                    bad.append("%r/%r want %s model %s got %s" % (pr[:40], rf[:40], want, model, got))
            print("    %d labelled pairs" % len(LABELLED))
            for b in bad:
                print("    MISMATCH " + b)
            return not bad, "%d mismatches" % len(bad)
        case("names: labelled webpki pairs (tokio's dns_id_matches and the Python model both agree with the labels)", c_labelled)

        def c_random():
            rng = random.Random(20261219)
            alphabet = b"ab*.-_1A."
            pairs = []
            for _ in range(20000):
                def name():
                    k = rng.randint(0, 14)
                    return bytes(rng.choice(alphabet) for _ in range(k))
                pr = name()
                rf = pr if rng.random() < 0.3 else name()
                if rng.random() < 0.3 and pr.startswith(b"*.") and len(pr) > 2:
                    rf = b"xy" + pr[1:]
                pairs.append((pr, rf))
            path = os.path.join(tmp, "pairs.txt")
            with open(path, "wb") as f:
                f.write(b"\n".join(a + b" " + b for a, b in pairs) + b"\n")
            r = subprocess.run([B, "dnsbatch", path], capture_output=True, timeout=300)
            got = r.stdout.decode().split()
            want = ["T" if webpki_match(a, b) else "F" for a, b in pairs]
            diff = [i for i in range(len(pairs)) if i >= len(got) or got[i] != want[i]]
            print("    %d pairs, %d true by the model, %d differences" % (len(pairs), want.count("T"), len(diff)))
            for i in diff[:10]:
                print("    DIFF %r %r model %s got %s" % (pairs[i][0], pairs[i][1], want[i], got[i] if i < len(got) else None))
            return not diff and len(got) == len(pairs), "%d differences" % len(diff)
        case("names: 20000 random pairs, tokio's dns_id_matches against the Python webpki model", c_random)

        def c_random_long():
            rng = random.Random(4242)
            alphabet = b"abzAZ09-_.*"
            pairs = []
            for _ in range(60000):
                labels = [bytes(rng.choice(alphabet) for _ in range(rng.choice([1, 1, 2, 3, 5, 62, 63, 64])))
                          for _ in range(rng.randint(1, 5))]
                pr = b".".join(labels)
                if rng.random() < 0.3:
                    pr = b"*." + pr
                if rng.random() < 0.1:
                    pr += b"."
                if rng.random() < 0.5:
                    rl = list(labels)
                    if pr.startswith(b"*.") and rng.random() < 0.7:
                        rl = [bytes(rng.choice(b"abcXY019_-") for _ in range(rng.randint(1, 4)))] + rl
                    rf = b".".join(rl)
                    if rng.random() < 0.5:
                        rf = rf.upper() if rng.random() < 0.5 else rf
                else:
                    rf = b".".join(bytes(rng.choice(alphabet) for _ in range(rng.randint(1, 6)))
                                   for _ in range(rng.randint(1, 5)))
                if rng.random() < 0.15:
                    rf += b"."
                if rng.random() < 0.05:
                    rf = (b"a" * 63 + b".") * 3 + b"a" * rng.choice([59, 60, 61, 62])
                    pr = rf
                pairs.append((pr, rf))
            path = os.path.join(tmp, "pairs-long.txt")
            with open(path, "wb") as f:
                f.write(b"\n".join(a + b" " + b for a, b in pairs) + b"\n")
            r = subprocess.run([B, "dnsbatch", path], capture_output=True, timeout=300)
            got = r.stdout.decode().split()
            want = ["T" if webpki_match(a, b) else "F" for a, b in pairs]
            diff = [i for i in range(len(pairs)) if i >= len(got) or got[i] != want[i]]
            print("    %d pairs, %d true by the model, %d differences" % (len(pairs), want.count("T"), len(diff)))
            for i in diff[:10]:
                print("    DIFF %r %r model %s got %s" % (pairs[i][0], pairs[i][1], want[i], got[i] if i < len(got) else None))
            return not diff and len(got) == len(pairs), "%d differences" % len(diff)
        case("names: 60000 random pairs (labels up to 64 bytes, names near 253 bytes, trailing dots, case) against the model",
             c_random_long)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


NODE_SERVER = r"""
const https = require('https');
const fs = require('fs');
const [cert, key] = process.argv.slice(1);
const s = https.createServer({cert: fs.readFileSync(cert), key: fs.readFileSync(key), minVersion: 'TLSv1.3'}, (req, res) => {
  const parts = [];
  req.on('data', d => parts.push(d));
  req.on('end', () => {
    const body = Buffer.concat(parts);
    if (req.url.startsWith('/chunked')) {
      res.writeHead(200, {'content-type': 'text/plain'});
      for (let i = 0; i < 50; i++) res.write('x'.repeat(1000));
      res.end();
      return;
    }
    const out = Buffer.from(JSON.stringify({method: req.method, len: body.length, auth: req.headers['authorization'] || null}));
    res.writeHead(200, {'content-type': 'application/json', 'content-length': out.length});
    res.end(out);
  });
});
s.listen(0, '127.0.0.1', () => { console.log('port ' + s.address().port); });
"""


def node_cases():
    node = shutil.which("node")
    if not node:
        print("node not installed: Node interop not run")
        return
    v = subprocess.run([node, "--version"], capture_output=True, text=True).stdout.strip()
    print("node --version: " + v)
    proc = subprocess.Popen([node, "-e", NODE_SERVER, p("server.pem"), p("server.key")], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    line = proc.stdout.readline().strip()
    try:
        port = int(line.split()[1])

        def c_node():
            res, _, _ = run(url="https://localhost:%d/j" % port, method="POST", kind="json", body=30, ca=p("ca.pem"),
                            bearer="nodetok", count=3)
            it = items(res)
            return both(expect_ok(res, 200), ([d["reused"] for d in it] == ["false", "true", "true"], "reuse"))
        case("interop: Node https server, POST json, keep-alive", c_node)

        def c_node_chunked():
            res, _, _ = run(url="https://localhost:%d/chunked" % port, ca=p("ca.pem"), limit=60000)
            return expect_ok(res, 200, 50000, b"x" * 50000)
        case("interop: Node https server, chunked response", c_node_chunked)

        def c_node_limit():
            res, _, _ = run(url="https://localhost:%d/chunked" % port, ca=p("ca.pem"), limit=49999)
            return expect_err(res, "limit", 5, -25)
        case("interop: Node chunked response over the limit -> limit", c_node_limit)
    finally:
        proc.kill()
        proc.wait()


def main():
    srv = Server(app)
    try:
        plain_cases(srv)
        pool_cases(srv)
        redirect_cases(srv)
        timeout_cases(srv)
    finally:
        srv.close()
    tls_cases()
    names_cases()
    openssl_cases()
    interop_cases()
    node_cases()
    passed = sum(1 for _, ok in RESULTS if ok)
    print("\n%d of %d cases passed" % (passed, len(RESULTS)))
    for name, ok in RESULTS:
        if not ok:
            print("FAILED: " + name)
    return 0 if passed == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
