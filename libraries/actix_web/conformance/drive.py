#!/opt/homebrew/bin/python3.12 -I
"""Conformance driver for the actix_web library, through the demo server.

    python3.12 -I conformance/drive.py conformance/demo/target/debug/actix_web_demo [--fast]

Loopback only. Starts the demo server in each mode (g: operator gateway,
c: niue-core, v: kyc-vault), sends raw HTTP/1.1 over sockets and checks the
answers against what actix-web 4.15.0 / actix-http 3.18.12 / actix-cors 0.7.2
do. Each expectation names its actix source; expectations marked
"library choice" are where the library deliberately differs (NOTES.md,
"Differences from actix"). Then a few curl runs, the concurrency run and the
graceful stop. `--fast` skips the 5-second timeout cases.

Exit status 0 only when every case passes.
"""

import email.utils
import os
import socket
import subprocess
import sys
import threading
import time

BIN = sys.argv[1]
FAST = "--fast" in sys.argv[2:]
VARY = b"Origin, Access-Control-Request-Method, Access-Control-Request-Headers"
GW_ORIGIN = b"https://niue-gateway.soramitsu.io"
NDB_ORIGIN = b"https://niue-ndb.soramitsu.io"
VAULT_DEFAULTS = [
    (b"cache-control", b"no-store"),
    (b"pragma", b"no-cache"),
    (b"x-content-type-options", b"nosniff"),
    (b"referrer-policy", b"no-referrer"),
]

RESULTS = {"pass": 0, "fail": 0}
FAILURES = []


def report(name, problems):
    if problems:
        RESULTS["fail"] += 1
        FAILURES.append(name)
        print("FAIL", name)
        for p in problems:
            print("     ", p)
    else:
        RESULTS["pass"] += 1
        print("PASS", name)


# ---------------------------------------------------------------------------
# Server process.


class Server:
    def __init__(self, mode, bound=1024):
        self.mode = mode
        self.proc = subprocess.Popen(
            [BIN, mode, "0", str(bound)],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        line = self.proc.stdout.readline().decode()
        if not line.startswith("port "):
            raise SystemExit("demo did not start: %r" % line)
        self.port = int(line.split()[1])
        self.out = b""

    def stop(self, timeout=40):
        try:
            c = Conn(self.port)
            c.send(b"POST /__demo/stop HTTP/1.1\r\nHost: t\r\nContent-Length: 0\r\n\r\n")
            c.response()
            c.close()
        except OSError:
            pass
        try:
            out, _ = self.proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            self.proc.kill()  # the PID we started
            out, _ = self.proc.communicate()
        self.out = out
        return self.proc.returncode, out


# ---------------------------------------------------------------------------
# A small HTTP/1.1 client over a raw socket.


class Resp:
    def __init__(self, version, status, reason, headers, body, raw):
        self.version = version
        self.status = status
        self.reason = reason
        self.headers = headers
        self.body = body
        self.raw = raw

    def all(self, name):
        return [v for (k, v) in self.headers if k == name]

    def get(self, name):
        v = self.all(name)
        return v[0] if v else None

    def __repr__(self):
        return "Resp(%s %d %r body=%r)" % (self.version, self.status, self.headers, self.body[:80])


class Conn:
    def __init__(self, port, timeout=15):
        self.s = socket.create_connection(("127.0.0.1", port), timeout=timeout)
        self.buf = b""

    def send(self, b):
        self.s.sendall(b)

    def shut_write(self):
        self.s.shutdown(socket.SHUT_WR)

    def close(self):
        try:
            self.s.close()
        except OSError:
            pass

    def _fill(self):
        d = self.s.recv(65536)
        if not d:
            raise EOFError
        self.buf += d

    def read_until(self, sep):
        while sep not in self.buf:
            self._fill()
        i = self.buf.index(sep) + len(sep)
        out, self.buf = self.buf[:i], self.buf[i:]
        return out

    def read_n(self, n):
        while len(self.buf) < n:
            self._fill()
        out, self.buf = self.buf[:n], self.buf[n:]
        return out

    def read_to_eof(self):
        try:
            while True:
                self._fill()
        except (EOFError, ConnectionResetError):
            pass
        out, self.buf = self.buf, b""
        return out

    def response(self, head=False):
        raw = self.read_until(b"\r\n\r\n")
        lines = raw[:-4].split(b"\r\n")
        first = lines[0].split(b" ", 2)
        version, status = first[0], int(first[1])
        reason = first[2] if len(first) > 2 else b""
        headers = []
        for ln in lines[1:]:
            k, v = ln.split(b":", 1)
            headers.append((k.lower(), v.strip(b" \t")))
        r = Resp(version, status, reason, headers, b"", raw)
        te = r.get(b"transfer-encoding")
        cl = r.get(b"content-length")
        if status == 101 or 100 <= status < 200 or head or status in (204, 304):
            return r
        if te is not None and te.lower() == b"chunked":
            body = b""
            while True:
                size_line = self.read_until(b"\r\n")
                size = int(size_line.split(b";")[0], 16)
                if size == 0:
                    self.read_until(b"\r\n")
                    break
                body += self.read_n(size)
                self.read_n(2)
            r.body = body
        elif cl is not None:
            r.body = self.read_n(int(cl))
        else:
            r.body = self.read_to_eof()
        return r

    def at_eof(self, wait=3.0):
        """True when the peer closed the connection (nothing else arrived)."""
        if self.buf:
            return False
        self.s.settimeout(wait)
        try:
            d = self.s.recv(1)
        except socket.timeout:
            return False
        except (ConnectionResetError, BrokenPipeError):
            return True
        finally:
            self.s.settimeout(15)
        if d:
            self.buf += d
            return False
        return True


def req(method, path, headers=(), body=b"", version=b"HTTP/1.1", host=True):
    lines = [method + b" " + path + b" " + version]
    if host:
        lines.append(b"Host: 127.0.0.1")
    for k, v in headers:
        lines.append(k + b": " + v)
    if body and not any(k.lower() in (b"content-length", b"transfer-encoding") for k, _ in headers):
        lines.append(b"Content-Length: " + str(len(body)).encode())
    return b"\r\n".join(lines) + b"\r\n\r\n" + body


def one(port, raw, head=False):
    c = Conn(port)
    c.send(raw)
    r = c.response(head=head)
    c.close()
    return r


def chunked(parts):
    out = b""
    for p in parts:
        out += b"%x\r\n" % len(p) + p + b"\r\n"
    return out + b"0\r\n\r\n"


# ---------------------------------------------------------------------------
# Checks shared by every application response.


def std(r, problems, cors=True, defaults=None, framing=True):
    d = r.get(b"date")
    if d is None or len(d) != 29:
        problems.append("date missing or not 29 bytes: %r" % d)
    else:
        try:
            t = email.utils.parsedate_to_datetime(d.decode()).timestamp()
            if abs(t - time.time()) > 30:
                problems.append("date far from now: %r" % d)
        except (TypeError, ValueError):
            problems.append("date does not parse: %r" % d)
    if len(r.all(b"date")) != 1:
        problems.append("date not exactly once")
    if framing and r.status != 101:
        cls = r.all(b"content-length")
        tes = r.all(b"transfer-encoding")
        if len(cls) + len(tes) != 1:
            problems.append("framing fields %r %r" % (cls, tes))
        if cls and int(cls[0]) != len(r.body):
            problems.append("content-length %r but body %d" % (cls, len(r.body)))
    if cors:
        if r.all(b"vary") != [VARY]:
            problems.append("vary %r (actix-cors add_vary_header on every response)" % r.all(b"vary"))
    if defaults is not None:
        for k, v in defaults:
            if r.all(k) != [v]:
                problems.append("default header %r: %r" % (k, r.all(k)))


def expect(problems, cond, msg):
    if not cond:
        problems.append(msg)


def csv_set(v):
    return set(x.strip() for x in (v or b"").split(b",") if x.strip())


# ---------------------------------------------------------------------------
# Gateway mode (and the dispatcher cases, which do not depend on the mode).


def gateway_cases(port):
    # GET /healthz: 200, empty, cache-control no-store (operator-gateway main.rs:644).
    p = []
    r = one(port, req(b"GET", b"/healthz"))
    expect(p, r.status == 200 and r.body == b"", "status/body %r" % r)
    expect(p, r.all(b"cache-control") == [b"no-store"], "cache-control %r" % r.all(b"cache-control"))
    expect(p, r.get(b"content-type") is None, "content-type on empty 200")
    expect(p, r.version == b"HTTP/1.1", "version %r" % r.version)
    std(r, p)
    report("g healthz", p)

    # App::route: wrong method falls through to the default 404 (app.rs:227,
    # app_service.rs:71): empty, no content-type, still through CORS (vary).
    for method, path, name in [
        (b"POST", b"/healthz", "wrong method on App::route -> 404"),
        (b"GET", b"/nope", "unknown path -> 404"),
        (b"GET", b"/healthz/", "trailing slash is significant -> 404"),
        (b"HEAD", b"/healthz", "HEAD is not GET -> 404"),
        (b"get", b"/healthz", "method is case-sensitive -> 404"),
        (b"DELETE", b"/v1/auth/session", "DELETE on POST route -> 404"),
    ]:
        p = []
        r = one(port, req(method, path), head=(method == b"HEAD"))
        expect(p, r.status == 404 and r.body == b"", "got %r" % r)
        expect(p, r.get(b"content-type") is None, "content-type on 404")
        expect(p, r.get(b"allow") is None, "allow on 404")
        std(r, p)
        report("g " + name, p)

    # actix-router requotes the path before matching (url.rs Quoter).
    p = []
    r = one(port, req(b"GET", b"/%68ealthz"))
    expect(p, r.status == 200, "got %r" % r)
    r = one(port, req(b"GET", b"/healthz?x=1"))
    expect(p, r.status == 200, "query string: %r" % r)
    report("g percent-decoded path and query string", p)

    # Keep-alive: three requests on one connection.
    p = []
    c = Conn(port)
    for i in range(3):
        c.send(req(b"GET", b"/healthz"))
        r = c.response()
        expect(p, r.status == 200 and r.get(b"connection") is None, "request %d %r" % (i, r))
    expect(p, not c.at_eof(0.3), "server closed a keep-alive connection")
    c.close()
    report("g keep-alive, three requests", p)

    # Pipelining: ten requests in one write, answered in order (dispatcher queue).
    p = []
    c = Conn(port)
    batch = []
    for i in range(10):
        if i % 3 == 0:
            batch.append(req(b"GET", b"/healthz"))
        elif i % 3 == 1:
            batch.append(req(b"GET", b"/missing%d" % i))
        else:
            body = b'{"n":%d}' % i
            batch.append(req(b"POST", b"/v1/auth/session", [(b"Content-Type", b"application/json")], body))
    c.send(b"".join(batch))
    for i in range(10):
        r = c.response()
        want = 200 if i % 3 != 1 else 404
        expect(p, r.status == want, "response %d: %r" % (i, r))
        if i % 3 == 2:
            expect(p, r.body == b'{"n":%d}' % i, "echo %d: %r" % (i, r.body))
    c.close()
    report("g pipelining, ten requests in one write", p)

    # HTTP/1.0: response version follows the request (codec sets it); no
    # keep-alive unless asked, then `connection: keep-alive`.
    p = []
    c = Conn(port)
    c.send(req(b"GET", b"/healthz", version=b"HTTP/1.0"))
    r = c.response()
    expect(p, r.version == b"HTTP/1.0" and r.status == 200, "got %r" % r)
    expect(p, r.get(b"connection") is None, "connection %r" % r.get(b"connection"))
    expect(p, c.at_eof(), "HTTP/1.0 without keep-alive stayed open")
    c.close()
    c = Conn(port)
    c.send(req(b"GET", b"/healthz", [(b"Connection", b"keep-alive")], version=b"HTTP/1.0"))
    r = c.response()
    expect(p, r.get(b"connection") == b"keep-alive", "1.0 keep-alive: %r" % r)
    c.send(req(b"GET", b"/healthz", [(b"Connection", b"keep-alive")], version=b"HTTP/1.0"))
    r = c.response()
    expect(p, r.status == 200, "second 1.0 request %r" % r)
    c.close()
    report("g HTTP/1.0 with and without keep-alive", p)

    p = []
    c = Conn(port)
    c.send(req(b"GET", b"/healthz", [(b"Connection", b"close")]))
    r = c.response()
    expect(p, r.status == 200 and r.get(b"connection") == b"close", "got %r" % r)
    expect(p, c.at_eof(), "not closed after connection: close")
    c.close()
    report("g Connection: close", p)

    # web::Json with the gateway's JsonConfig: limit 8192, every error mapped to
    # 400 INVALID_REQUEST JSON with cache-control no-store (main.rs:683-695).
    envelope = b'{"error":{"code":"INVALID_REQUEST","message":"Request is invalid.","details":{}}}'
    for ct, ok in [
        (b"application/json", True),
        (b"application/json; charset=utf-8", True),
        (b"application/problem+json", True),
        (b"text/json", True),
        (b"text/plain", False),
        (b"application/jsonx", False),
        (None, False),
    ]:
        p = []
        hs = [(b"Content-Type", ct)] if ct is not None else []
        r = one(port, req(b"POST", b"/v1/auth/session", hs, b'{"x":1}'))
        if ok:
            expect(p, r.status == 200 and r.body == b'{"x":1}', "got %r" % r)
        else:
            expect(p, r.status == 400 and r.body == envelope, "got %r" % r)
            expect(p, r.get(b"content-type") == b"application/json", "ct %r" % r.get(b"content-type"))
        expect(p, r.all(b"cache-control") == [b"no-store"], "cache-control")
        std(r, p)
        report("g JSON gate content type %r" % ct, p)

    p = []
    big = b'{"x":"' + b"a" * 8190 + b'"}'
    r = one(port, req(b"POST", b"/v1/auth/session", [(b"Content-Type", b"application/json")], big))
    expect(p, r.status == 400 and r.body == envelope, "got %r" % r)
    exact = b'{"x":"' + b"a" * (8192 - 8) + b'"}'
    r = one(port, req(b"POST", b"/v1/auth/session", [(b"Content-Type", b"application/json")], exact))
    expect(p, len(exact) == 8192 and r.status == 200 and r.body == exact, "8192 bytes: %r" % r)
    report("g JSON over 8192 -> 400 envelope; exactly 8192 accepted", p)

    # web::Bytes with PayloadConfig::new(8192): 413 "payload reached size limit".
    p = []
    r = one(port, req(b"PUT", b"/v1/niue/retail-limit-policy", [], b"z" * 8193))
    expect(p, r.status == 413 and r.body == b"payload reached size limit", "got %r" % r)
    expect(p, r.get(b"content-type") == b"text/plain; charset=utf-8", "ct %r" % r.get(b"content-type"))
    std(r, p)
    r = one(port, req(b"PUT", b"/v1/niue/retail-limit-policy", [], b"0123456789"))
    expect(p, r.status == 200 and r.body == b"0123456789", "echo %r" % r)
    report("g PayloadConfig 8192: 413 over, echo under", p)

    p = []
    body = chunked([b"a" * 10, b"b" * 50, b"c" * 40])
    r = one(port, req(b"PUT", b"/v1/niue/retail-limit-policy", [(b"Transfer-Encoding", b"chunked")], body))
    expect(p, r.status == 200 and r.body == b"a" * 10 + b"b" * 50 + b"c" * 40, "got %r" % r)
    body = chunked([b"q" * 5000, b"q" * 5000])
    r = one(port, req(b"PUT", b"/v1/niue/retail-limit-policy", [(b"Transfer-Encoding", b"chunked")], body))
    expect(p, r.status == 413 and r.body == b"payload reached size limit", "over: %r" % r)
    report("g chunked request body: decoded echo; streamed overflow 413", p)

    p = []
    c = Conn(port)
    c.send(req(b"PUT", b"/v1/niue/retail-limit-policy", [(b"Transfer-Encoding", b"chunked")], b"zz\r\nab\r\n0\r\n\r\n"))
    r = c.response()
    # actix-http: the decoder error gives the payload EncodingCorrupted, so
    # web::Bytes answers 400 with PayloadError's text; the dispatcher then
    # also queues an empty 400 and closes (not reproduced: NOTES).
    expect(p, r.status == 400 and r.body == b"can not decode content-encoding", "got %r" % r)
    expect(p, c.at_eof(), "connection not closed after malformed chunked body")
    c.close()
    report("g malformed chunked body -> 400 EncodingCorrupted text and close", p)

    # An incomplete body: PayloadError::Incomplete(None) -> 400 with its Display.
    p = []
    c = Conn(port)
    c.send(b"PUT /v1/niue/retail-limit-policy HTTP/1.1\r\nHost: t\r\nContent-Length: 100\r\n\r\n0123456789")
    c.shut_write()
    r = c.response()
    expect(p, r.status == 400 and r.body == b"payload reached EOF before completing: None", "got %r" % r)
    c.close()
    report("g incomplete body -> 400 PayloadError::Incomplete text", p)

    # The gateway's bearer rule (verify_operator_bearer).
    p = []
    r = one(port, req(b"GET", b"/v1/auth/whoami"))
    expect(p, r.status == 401, "missing: %r" % r)
    r = one(port, req(b"GET", b"/v1/auth/whoami", [(b"Authorization", b"Bearer abc")]))
    expect(p, r.status == 200 and r.body == b'{"token_bytes":3}', "ok: %r" % r)
    r = one(port, req(b"GET", b"/v1/auth/whoami", [(b"Authorization", b"Bearer a"), (b"Authorization", b"Bearer b")]))
    expect(p, r.status == 401, "duplicate: %r" % r)
    r = one(port, req(b"GET", b"/v1/auth/whoami", [(b"Authorization", b"Basic abc")]))
    expect(p, r.status == 401, "basic: %r" % r)
    r = one(port, req(b"GET", b"/v1/auth/whoami", [(b"Authorization", b"Bearer ")]))
    expect(p, r.status == 401, "empty token: %r" % r)
    report("g bearer rule", p)

    p = []
    r = one(port, req(b"GET", b"/v1/audit/events?cursor=a%20b&x=1"))
    expect(p, r.status == 200 and b"query=a%20b\n" in r.body and b"route=7\n" in r.body, "got %r" % r)
    report("g query parameter (raw value)", p)

    # CORS, actual requests (actix-cors 0.7.2 middleware.rs call /
    # augment_response_headers): allowed origin echoed; others pass without it.
    p = []
    r = one(port, req(b"GET", b"/healthz", [(b"Origin", GW_ORIGIN)]))
    expect(p, r.status == 200 and r.get(b"access-control-allow-origin") == GW_ORIGIN, "got %r" % r)
    expect(p, r.get(b"access-control-expose-headers") is None, "expose on gateway")
    expect(p, r.get(b"access-control-allow-credentials") is None, "credentials on gateway")
    std(r, p)
    r = one(port, req(b"GET", b"/healthz", [(b"Origin", b"https://evil.example")]))
    expect(p, r.status == 200 and r.get(b"access-control-allow-origin") is None, "mismatch: %r" % r)
    std(r, p)
    r = one(port, req(b"GET", b"/nope", [(b"Origin", GW_ORIGIN)]))
    expect(p, r.status == 404 and r.get(b"access-control-allow-origin") == GW_ORIGIN, "404: %r" % r)
    report("g CORS actual requests", p)

    # CORS preflight (handle_preflight).
    p = []
    r = one(port, req(b"OPTIONS", b"/v1/auth/session", [
        (b"Origin", GW_ORIGIN), (b"Access-Control-Request-Method", b"POST"),
        (b"Access-Control-Request-Headers", b"content-type, authorization")]))
    expect(p, r.status == 200 and r.body == b"", "got %r" % r)
    expect(p, r.get(b"access-control-allow-origin") == GW_ORIGIN, "acao %r" % r.get(b"access-control-allow-origin"))
    expect(p, csv_set(r.get(b"access-control-allow-methods")) == {b"GET", b"POST", b"PUT", b"OPTIONS"},
           "methods %r" % r.get(b"access-control-allow-methods"))
    expect(p, csv_set(r.get(b"access-control-allow-headers")) ==
           {b"authorization", b"content-type", b"x-request-id", b"x-correlation-id", b"idempotency-key"},
           "headers %r" % r.get(b"access-control-allow-headers"))
    expect(p, r.get(b"access-control-max-age") == b"600", "max-age %r" % r.get(b"access-control-max-age"))
    expect(p, r.get(b"content-type") is None, "content-type on preflight")
    std(r, p)
    report("g CORS preflight accepted", p)

    for hs, text, name in [
        ([(b"Origin", b"https://evil.example"), (b"Access-Control-Request-Method", b"POST")],
         b"Origin is not allowed to make this request", "origin"),
        ([(b"Access-Control-Request-Method", b"POST")],
         b"Request header `Origin` is required but was not provided", "missing origin"),
        ([(b"Origin", GW_ORIGIN), (b"Access-Control-Request-Method", b"DELETE")],
         b"Requested method is not allowed", "method"),
        ([(b"Origin", GW_ORIGIN), (b"Access-Control-Request-Method", b"POST"),
          (b"Access-Control-Request-Headers", b"x-evil")],
         b"One or more request headers are not allowed", "header"),
    ]:
        p = []
        r = one(port, req(b"OPTIONS", b"/v1/auth/session", hs))
        expect(p, r.status == 400 and r.body == text, "got %r" % r)
        expect(p, r.get(b"content-type") is None, "content-type %r" % r.get(b"content-type"))
        expect(p, r.get(b"vary") is None, "vary on refused preflight (actix: req.error_response, no vary)")
        expect(p, r.get(b"access-control-allow-origin") is None, "acao on refused preflight")
        std(r, p, cors=False)
        report("g CORS preflight refused: %s" % name, p)

    p = []
    r = one(port, req(b"OPTIONS", b"/v1/auth/session", [(b"Origin", GW_ORIGIN)]))
    expect(p, r.status == 404, "OPTIONS without Access-Control-Request-Method: %r" % r)
    report("g OPTIONS that is not a preflight is routed -> 404", p)

    # Expect: 100-continue (dispatcher send_continue).
    p = []
    c = Conn(port)
    c.send(b"POST /v1/auth/session HTTP/1.1\r\nHost: t\r\nContent-Type: application/json\r\n"
           b"Content-Length: 7\r\nExpect: 100-continue\r\n\r\n")
    interim = c.read_until(b"\r\n\r\n")
    expect(p, interim == b"HTTP/1.1 100 Continue\r\n\r\n", "interim %r" % interim)
    c.send(b'{"e":1}')
    r = c.response()
    expect(p, r.status == 200 and r.body == b'{"e":1}', "got %r" % r)
    c.close()
    report("g Expect: 100-continue", p)

    # Dispatcher-level errors: empty response, then close (dispatcher.rs).
    def disp(raw, status, name, note=""):
        p = []
        c = Conn(port)
        try:
            c.send(raw)
            r = c.response()
            expect(p, r.status == status and r.body == b"", "got %r%s" % (r, note))
            expect(p, r.get(b"vary") is None, "vary on dispatcher error")
            std(r, p, cors=False)
            expect(p, c.at_eof(), "not closed")
        except (EOFError, ConnectionResetError) as e:
            p.append("no response: %r" % e)
        c.close()
        report("g " + name, p)

    disp(b"GET /healthz HTTP/1.1\r\nHost: t\r\nX-Big: " + b"a" * 140000 + b"\r\n\r\n", 431,
         "head over 131072 bytes -> 431")
    many = b"".join(b"X-F%d: v\r\n" % i for i in range(96))
    disp(b"GET /healthz HTTP/1.1\r\nHost: t\r\n" + many + b"\r\n", 431, "97 fields -> 431")
    p = []
    ok_many = b"".join(b"X-F%d: v\r\n" % i for i in range(95))
    r = one(port, b"GET /healthz HTTP/1.1\r\nHost: t\r\n" + ok_many + b"\r\n")
    expect(p, r.status == 200, "96 fields: %r" % r)
    report("g 96 fields accepted", p)
    disp(b"GET  /healthz HTTP/1.1\r\nHost: t\r\n\r\n", 400, "malformed request line -> 400")
    disp(b"GET /healthz HTTP/1.1\r\nHost: t\r\nBad Header: x\r\n\r\n", 400, "space in field name -> 400")
    disp(b"POST /v1/auth/session HTTP/1.1\r\nHost: t\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
         400, "Content-Length with Transfer-Encoding -> 400")
    disp(b"POST /v1/auth/session HTTP/1.1\r\nHost: t\r\nContent-Length: 4\r\nContent-Length: 5\r\n\r\nabcde",
         400, "conflicting Content-Length -> 400")
    disp(b"GET http://127.0.0.1/healthz HTTP/1.1\r\nHost: t\r\n\r\n", 400,
         "absolute-form target -> 400 (library choice; actix routes its path)")
    disp(b"GET /healthz HTTP/1.1\r\nHost: t\r\nContent-Length: 99999999999\r\n\r\n", 413,
         "Content-Length above max_body -> 413 (library limit)")

    # actix-http 3.18.12 decoder.rs:291 refuses an HTTP/1.1 request without
    # Host and (:137) a second Host field. (The gateway's 3.13.6 accepted a
    # missing Host; the library follows 3.18.12 and RFC 9112 for all four.)
    disp(req(b"GET", b"/healthz", host=False), 400, "HTTP/1.1 without Host -> 400 (actix-http 3.18.12)")
    disp(req(b"GET", b"/healthz", [(b"Host", b"other")]), 400, "two Host fields -> 400")
    disp(req(b"POST", b"/v1/niue/retail-limit-policy", [(b"Transfer-Encoding", b"chunked")], chunked([b"ab"]),
             version=b"HTTP/1.0"), 400, "Transfer-Encoding on HTTP/1.0 -> 400 (decoder.rs:297)")
    p = []
    r = one(port, req(b"GET", b"/healthz", version=b"HTTP/1.0", host=False))
    expect(p, r.status == 200, "1.0 without Host: %r" % r)
    report("g HTTP/1.0 without Host is served", p)

    if FAST:
        return
    # Head timeout on the first request: 408 after client_request_timeout (5 s),
    # even with no byte sent (poll_head_timer); then close.
    for raw, name in [(b"", "no byte"), (b"GET /healthz HTTP/1.1\r\nHo", "partial head")]:
        p = []
        c = Conn(port)
        t0 = time.time()
        if raw:
            c.send(raw)
        try:
            r = c.response()
            dt = time.time() - t0
            expect(p, r.status == 408 and r.body == b"", "got %r" % r)
            expect(p, 4.5 <= dt <= 8.0, "after %.2f s" % dt)
            expect(p, c.at_eof(), "not closed after 408")
        except (EOFError, ConnectionResetError) as e:
            p.append("no 408: %r" % e)
        c.close()
        report("g first-request head timeout (%s) -> 408 after 5 s" % name, p)

    # Keep-alive timeout: closed without a response after 5 s idle (poll_ka_timer).
    p = []
    c = Conn(port)
    c.send(req(b"GET", b"/healthz"))
    c.response()
    t0 = time.time()
    closed = c.at_eof(9.0)
    dt = time.time() - t0
    expect(p, closed and 4.5 <= dt <= 8.0, "closed=%s after %.2f s" % (closed, dt))
    c.close()
    report("g keep-alive idle close after 5 s, no response", p)


# ---------------------------------------------------------------------------
# niue-core mode.


def core_cases(port):
    js = [(b"Content-Type", b"application/json")]

    # web::resource(..).route(web::post()): wrong method -> 405 with Allow
    # (resource.rs default service, guard::RegisteredMethods).
    for method in [b"GET", b"DELETE", b"PUT"]:
        p = []
        r = one(port, req(method, b"/v1/redemptions/op-1/maker"))
        expect(p, r.status == 405 and r.body == b"" and r.get(b"allow") == b"POST", "got %r" % r)
        std(r, p)
        report("c %s on web::resource POST -> 405 Allow: POST" % method.decode(), p)

    p = []
    r = one(port, req(b"GET", b"/v1/validation-fee/verification-receipt"))
    expect(p, r.status == 405 and r.get(b"allow") == b"POST", "got %r" % r)
    report("c GET /v1/validation-fee/verification-receipt -> 405", p)

    p = []
    r = one(port, req(b"POST", b"/v1/redemptions/op-1/maker", js, b'{"m":1}'))
    expect(p, r.status == 200 and r.body == b'{"m":1}', "got %r" % r)
    std(r, p)
    report("c POST maker echo", p)

    # JsonConfig::default().limit(16384) on maker: OverflowKnownLength.
    p = []
    body = b"[" + b"1," * 8191 + b"1]"
    r = one(port, req(b"POST", b"/v1/redemptions/op-1/maker", js, body))
    expect(p, len(body) == 16385, "body length %d" % len(body))
    expect(p, r.status == 413 and r.body ==
           b"JSON payload (16385 bytes) is larger than allowed (limit: 16384 bytes).", "got %r" % r)
    expect(p, r.get(b"content-type") == b"text/plain; charset=utf-8", "ct")
    std(r, p)
    report("c maker Content-Length 16385 -> 413 OverflowKnownLength text", p)

    # Chunked over the checker's 1024: Overflow { limit }.
    p = []
    body = chunked([b"[" + b"0," * 300, b"0," * 300 + b"0]"])
    r = one(port, req(b"POST", b"/v1/redemptions/op-1/checker", js + [(b"Transfer-Encoding", b"chunked")], body))
    expect(p, r.status == 413 and r.body == b"JSON payload has exceeded limit (1024 bytes).", "got %r" % r)
    report("c checker chunked 1203 bytes -> 413 Overflow text", p)

    p = []
    r = one(port, req(b"POST", b"/v1/redemptions/op-1/checker", [], b"{}"))
    expect(p, r.status == 400 and r.body == b"Content type error", "no ct: %r" % r)
    r = one(port, req(b"POST", b"/v1/redemptions/op-1/checker", [(b"Content-Type", b"text/plain")], b"x" * 5000))
    expect(p, r.status == 400 and r.body == b"Content type error",
           "content type is checked before the length (JsonBody::new): %r" % r)
    report("c JSON gate: Content type error (400, before the length check)", p)

    p = []
    c = Conn(port)
    c.send(b"POST /v1/redemptions/op-1/checker HTTP/1.1\r\nHost: t\r\nContent-Type: application/json\r\n"
           b"Content-Length: 50\r\n\r\n{\"a\":")
    c.shut_write()
    r = c.response()
    expect(p, r.status == 400 and r.body ==
           b"Error that occur during reading payload: payload reached EOF before completing: None", "got %r" % r)
    c.close()
    report("c JSON body cut short -> 400 JsonPayloadError::Payload text", p)

    p = []
    r = one(port, req(b"GET", b"/v1/redemptions/op%2F1"))
    expect(p, r.status == 200 and b"path=/v1/redemptions/op%2F1\n" in r.body and b"cap0=op%2F1\n" in r.body,
           "%%2F kept: %r" % r)
    r = one(port, req(b"GET", b"/v1/redemptions/%6Fp1"))
    expect(p, r.status == 200 and b"cap0=op1\n" in r.body and b"route=115\n" in r.body, "decoded: %r" % r)
    r = one(port, req(b"GET", b"/v1/redemptions/a%zz"))
    expect(p, r.status == 200 and b"cap0=a%zz\n" in r.body, "malformed escape kept: %r" % r)
    r = one(port, req(b"GET", b"/v1/redemptions/"))
    expect(p, r.status == 404, "empty capture: %r" % r)
    report("c captures after requoting", p)

    p = []
    r = one(port, req(b"GET", b"/v1/validation-fee/accounts/acc-9/statement/head"))
    expect(p, r.status == 200 and b"route=124\n" in r.body and b"cap0=acc-9\n" in r.body, "got %r" % r)
    r = one(port, req(b"POST", b"/v1/validation-fee/accounts/acc-9/statement", js, b"{}"))
    expect(p, r.status == 200 and r.body == b"{}", "statement post: %r" % r)
    report("c account routes", p)

    p = []
    r = one(port, req(b"PATCH", b"/v1/audit/events"))
    expect(p, r.status == 404 and r.get(b"allow") is None, "PATCH (two App routes, no resource): %r" % r)
    r = one(port, req(b"POST", b"/v1/audit/events", [], b"e" * 262145))
    expect(p, r.status == 413 and r.body == b"payload reached size limit", "audit over 256 KiB: %r" % r)
    r = one(port, req(b"POST", b"/v1/audit/events", [], b"e" * 262144))
    expect(p, r.status == 200 and len(r.body) == 262144, "audit at 256 KiB: %r" % r)
    report("c audit events: 404 for PATCH, PayloadConfig default 262144", p)

    p = []
    r = one(port, req(b"GET", b"/v1/niue/retail-limit-policy", [], b"x"))
    expect(p, r.status == 400, "GET with body: %r" % r)
    r = one(port, req(b"GET", b"/v1/niue/retail-limit-policy"))
    expect(p, r.status == 200 and b"route=126\n" in r.body, "GET without body: %r" % r)
    report("c GET retail-limit-policy body rule", p)

    p = []
    body = b'{"q":"' + os.urandom(400000).hex().encode() + b'"}'
    r = one(port, req(b"POST", b"/v1/validation-fee/quote", js, body))
    expect(p, r.status == 200 and r.body == body, "800 KB echo: status %d len %d" % (r.status, len(r.body)))
    report("c 800 KB JSON body under the 2 MiB default", p)

    p = []
    r = one(port, req(b"GET", b"/v1/capabilities", [(b"Origin", NDB_ORIGIN)]))
    expect(p, r.get(b"access-control-allow-origin") == NDB_ORIGIN, "acao %r" % r)
    expose = csv_set(r.get(b"access-control-expose-headers"))
    expect(p, {b"content-type", b"cache-control"} <= expose, "expose %r" % expose)
    std(r, p)
    report("c CORS expose_any_header lists the response's names", p)

    p = []
    r = one(port, req(b"OPTIONS", b"/v1/anything", [
        (b"Origin", GW_ORIGIN), (b"Access-Control-Request-Method", b"PATCH"),
        (b"Access-Control-Request-Headers", b"x-foo, x-bar")]))
    expect(p, r.status == 200, "got %r" % r)
    expect(p, r.get(b"access-control-allow-headers") == b"x-foo, x-bar", "allow_any_header echoes: %r"
           % r.get(b"access-control-allow-headers"))
    expect(p, r.get(b"access-control-max-age") == b"3600", "max-age")
    expect(p, csv_set(r.get(b"access-control-allow-methods")) ==
           {b"GET", b"POST", b"PUT", b"PATCH", b"DELETE", b"OPTIONS"}, "methods")
    report("c CORS preflight with allow_any_header", p)

    p = []
    c = Conn(port)
    c.send(b"POST /v1/audit/events HTTP/1.1\r\nHost: t\r\nContent-Length: 16777217\r\n\r\n")
    r = c.response()
    expect(p, r.status == 413 and c.at_eof(), "max_body: %r" % r)
    c.close()
    report("c Content-Length over 16 MiB refused before the body", p)

    # h1_chunked's wire-overhead bound (review F3): chunk-size lines may
    # spend at most 16 + 2 x chunk-size bytes each, plus 1024 bytes of slack
    # carried across the body. Over it: E_CHUNK_LINE_TOO_LONG -> E_MALFORMED,
    # the same answer as any malformed chunked body.
    p = []
    bloated = b"".join(b"1;ext=" + b"x" * 40 + b"\r\nz\r\n" for _ in range(200)) + b"0\r\n\r\n"
    c = Conn(port)
    c.send(req(b"POST", b"/v1/audit/events", [(b"Transfer-Encoding", b"chunked")], bloated))
    r = c.response()
    expect(p, r.status == 400 and r.body == b"can not decode content-encoding", "bloated lines: %r" % r)
    expect(p, c.at_eof(), "connection not closed after the overhead bound")
    c.close()
    plain = b"".join(b"1\r\nz\r\n" for _ in range(2000)) + b"0\r\n\r\n"
    r = one(port, req(b"POST", b"/v1/audit/events", [(b"Transfer-Encoding", b"chunked")], plain))
    expect(p, r.status == 200 and r.body == b"z" * 2000, "2000 one-byte chunks: %r" % r)
    few = b"".join(b"1;e=" + b"x" * 40 + b"\r\nz\r\n" for _ in range(10)) + b"0\r\n\r\n"
    r = one(port, req(b"POST", b"/v1/audit/events", [(b"Transfer-Encoding", b"chunked")], few))
    expect(p, r.status == 200 and r.body == b"z" * 10, "10 extended chunks within the slack: %r" % r)
    report("c chunk-line overhead bound -> 400 EncodingCorrupted text and close; within it accepted", p)

    p = []
    c = Conn(port)
    c.send(req(b"POST", b"/v1/redemptions/op-1/checker", js + [(b"Transfer-Encoding", b"chunked")],
               b"zz\r\n{}\r\n0\r\n\r\n"))
    r = c.response()
    expect(p, r.status == 400 and r.body ==
           b"Error that occur during reading payload: can not decode content-encoding", "json: %r" % r)
    expect(p, c.at_eof(), "json: not closed")
    c.close()
    c = Conn(port)
    c.send(req(b"POST", b"/__demo/form", [(b"Content-Type", b"application/x-www-form-urlencoded"),
                                          (b"Transfer-Encoding", b"chunked")], b"3\r\na=1\r\nq\r\n"))
    r = c.response()
    expect(p, r.status == 400 and r.body ==
           b"Error that occur during reading payload: can not decode content-encoding.", "form: %r" % r)
    expect(p, c.at_eof(), "form: not closed")
    c.close()
    report("c malformed chunked body through web::Json and web::Form -> their 400 texts", p)

    # web::Form with FormConfig::default() (16384), as niue-fi-core's Apple
    # sign-in callback (auth.rs). UrlEncoded::new: content type first, then
    # the known length; UrlencodedError's texts and statuses.
    form = [(b"Content-Type", b"application/x-www-form-urlencoded")]
    p = []
    r = one(port, req(b"POST", b"/__demo/form", form, b"code=abc&state=x%20y"))
    expect(p, r.status == 200 and r.body == b"code=abc&state=x%20y", "form echo: %r" % r)
    std(r, p)
    for ct in (b"Application/X-WWW-Form-Urlencoded; charset=UTF-8", b'application/x-www-form-urlencoded; charset="utf8"',
               b"application/x-www-form-urlencoded;charset=unicode-1-1-utf-8"):
        r = one(port, req(b"POST", b"/__demo/form", [(b"Content-Type", ct)], b"a=1"))
        expect(p, r.status == 200 and r.body == b"a=1", "%r: %r" % (ct, r))
    report("c web::Form accepted content types (UTF-8 labels, any case)", p)

    p = []
    for hs in ([], [(b"Content-Type", b"application/json")], [(b"Content-Type", b"multipart/form-data; boundary=x")],
               [(b"Content-Type", b"application/x-www-form-urlencoded; charset=bogus")]):
        r = one(port, req(b"POST", b"/__demo/form", hs, b"a=1"))
        expect(p, r.status == 415 and r.body == b"Content type error.", "%r: %r" % (hs, r))
        expect(p, r.get(b"content-type") == b"text/plain; charset=utf-8", "ct %r" % r.get(b"content-type"))
        std(r, p)
    r = one(port, req(b"POST", b"/__demo/form", [(b"Content-Type", b"text/plain")], b"x" * 20000))
    expect(p, r.status == 415, "content type is checked before the length: %r" % r)
    report("c web::Form refused content types -> 415 UrlencodedError::ContentType", p)

    p = []
    r = one(port, req(b"POST", b"/__demo/form", [(b"Content-Type", b"application/x-www-form-urlencoded; charset=latin1")],
                      b"a=1"))
    expect(p, r.status == 415, "latin1 (actix decodes it; refused here): %r" % r)
    report("c web::Form non-UTF-8 charset -> 415 (library choice, NOTES)", p)

    p = []
    r = one(port, req(b"POST", b"/__demo/form", form, b"a" * 16385))
    expect(p, r.status == 413 and r.body ==
           b"URL encoded payload is larger (16385 bytes) than allowed (limit: 16384 bytes).", "got %r" % r)
    r = one(port, req(b"POST", b"/__demo/form", form, b"a" * 16384))
    expect(p, r.status == 200 and len(r.body) == 16384, "at the limit: %r" % r)
    report("c web::Form Content-Length 16385 -> 413 Overflow text; 16384 accepted", p)

    p = []
    c = Conn(port)
    c.send(b"POST /__demo/form HTTP/1.1\r\nHost: t\r\nContent-Type: application/x-www-form-urlencoded\r\n"
           b"Content-Length: 50\r\n\r\na=1")
    c.shut_write()
    r = c.response()
    expect(p, r.status == 400 and r.body ==
           b"Error that occur during reading payload: payload reached EOF before completing: None.", "got %r" % r)
    c.close()
    report("c web::Form body cut short -> 400 UrlencodedError::Payload text", p)


# ---------------------------------------------------------------------------
# kyc-vault mode.


def vault_cases(port):
    p = []
    r = one(port, req(b"PUT", b"/v1/audit/events"))
    expect(p, r.status == 405 and r.get(b"allow") == b"POST, GET" and r.body == b"", "got %r" % r)
    std(r, p, defaults=VAULT_DEFAULTS)
    report("v PUT on a two-method resource -> 405 Allow: POST, GET + DefaultHeaders", p)

    p = []
    r = one(port, req(b"GET", b"/nope"))
    expect(p, r.status == 404, "got %r" % r)
    std(r, p, defaults=VAULT_DEFAULTS)
    r = one(port, req(b"GET", b"/healthz"))
    expect(p, r.status == 200, "healthz %r" % r)
    std(r, p, defaults=VAULT_DEFAULTS)
    report("v DefaultHeaders on 404 and 200, never duplicated", p)

    p = []
    r = one(port, req(b"HEAD", b"/v1/capabilities"), head=True)
    expect(p, r.status == 405 and r.get(b"allow") == b"GET", "HEAD: %r" % r)
    r = one(port, req(b"POST", b"/v1/kyc/submissions/me"))
    expect(p, r.status == 405 and r.get(b"allow") == b"GET", "POST me: %r" % r)
    r = one(port, req(b"GET", b"/v1/kyc/submissions/me"))
    expect(p, r.status == 200 and b"route=207\n" in r.body, "me: %r" % r)
    r = one(port, req(b"GET", b"/v1/kyc/submissions/sub-1"))
    expect(p, r.status == 200 and b"route=210\n" in r.body and b"cap0=sub-1\n" in r.body, "id: %r" % r)
    r = one(port, req(b"GET", b"/v1/kyc/submissions/sub-1/decision"))
    expect(p, r.status == 405 and r.get(b"allow") == b"POST", "decision GET: %r" % r)
    report("v resource routing: literal before capture, 405 per resource", p)

    # HttpResponse::streaming: chunked on HTTP/1.1, then keep-alive goes on.
    p = []
    c = Conn(port)
    c.send(req(b"GET", b"/v1/kyc/submissions/s/decrypt-stream?n=5&size=100"))
    r = c.response()
    want = b"".join(bytes([97 + i]) * 100 for i in range(5))
    expect(p, r.status == 200 and r.get(b"transfer-encoding") == b"chunked" and r.body == want, "got %r" % r)
    expect(p, r.get(b"content-length") is None, "content-length on a stream")
    std(r, p, defaults=VAULT_DEFAULTS)
    c.send(req(b"GET", b"/healthz"))
    r2 = c.response()
    expect(p, r2.status == 200, "request after the stream: %r" % r2)
    c.close()
    report("v streamed body, chunked, keep-alive after", p)

    p = []
    c = Conn(port)
    c.send(req(b"GET", b"/v1/kyc/submissions/s/decrypt-stream?n=3&size=7", version=b"HTTP/1.0"))
    r = c.response()
    want = b"aaaaaaabbbbbbbccccccc"
    expect(p, r.version == b"HTTP/1.0" and r.get(b"transfer-encoding") is None and r.body == want, "got %r" % r)
    c.close()
    report("v streamed body on HTTP/1.0 is close-delimited", p)

    p = []
    c = Conn(port)
    c.send(req(b"HEAD", b"/__demo/stream?n=4&size=10"), )
    try:
        r = c.response(head=True)
        p.append("HEAD on a GET-only App route answered %d" % r.status) if r.status != 404 else None
    except EOFError:
        p.append("no response")
    c.close()
    report("v HEAD /__demo/stream -> 404 (App::route GET only)", p)

    # The 101 hand-off.
    p = []
    c = Conn(port)
    c.send(req(b"GET", b"/v1/kyc/submissions/me/status/ws", [
        (b"Connection", b"Upgrade"), (b"Upgrade", b"websocket"),
        (b"Sec-WebSocket-Version", b"13"), (b"Sec-WebSocket-Key", b"dGhlIHNhbXBsZSBub25jZQ==")]) + b"early")
    r = c.response()
    expect(p, r.status == 101, "status %r" % r)
    expect(p, r.get(b"connection") == b"upgrade" and r.get(b"upgrade") == b"websocket", "headers %r" % r.headers)
    expect(p, r.get(b"content-length") is None and r.get(b"transfer-encoding") is None, "framing on 101")
    std(r, p, defaults=VAULT_DEFAULTS, framing=False)
    got = c.read_n(5)
    expect(p, got == b"early", "bytes after the head: %r" % got)
    c.send(b"\x81\x05hello")
    got = c.read_n(7)
    expect(p, got == b"\x81\x05hello", "echo after upgrade: %r" % got)
    c.shut_write()
    expect(p, c.at_eof(), "upgraded stream not closed after peer EOF")
    c.close()
    report("v 101 hand-off: head, buffered bytes, raw echo", p)

    # The same through Upgraded::into_stream + State::take_buffered_into (the
    # websocket lane's ws_io path): a pipelined second request's bytes and a
    # first frame sent with the head must all reach the new protocol, in order.
    p = []
    c = Conn(port)
    early = b"GET /healthz HTTP/1.1\r\nHost: t\r\n\r\n" + b"\x81\x02hi" + os.urandom(3000)
    c.send(req(b"GET", b"/__demo/ws-stream", [
        (b"Connection", b"Upgrade"), (b"Upgrade", b"websocket"),
        (b"Sec-WebSocket-Version", b"13"), (b"Sec-WebSocket-Key", b"dGhlIHNhbXBsZSBub25jZQ==")]) + early)
    r = c.response()
    expect(p, r.status == 101, "status %r" % r)
    expect(p, r.get(b"connection") == b"upgrade", "headers %r" % r.headers)
    got = c.read_n(len(early))
    expect(p, got == early, "bytes after the head: %d of %d, equal %r" % (len(got), len(early), got == early))
    big = os.urandom(100000)
    c.send(big)
    got = c.read_n(len(big))
    expect(p, got == big, "echo of 100,000 bytes over the raw stream")
    c.shut_write()
    expect(p, c.at_eof(), "stream not closed after peer EOF")
    c.close()
    report("v 101 hand-off through into_stream: buffered bytes first, then the stream", p)

    p = []
    r = one(port, req(b"OPTIONS", b"/v1/audit/events", [
        (b"Origin", NDB_ORIGIN), (b"Access-Control-Request-Method", b"POST")]))
    expect(p, r.status == 200 and r.get(b"access-control-allow-origin") == NDB_ORIGIN, "got %r" % r)
    std(r, p, defaults=VAULT_DEFAULTS)
    r = one(port, req(b"OPTIONS", b"/v1/audit/events", [
        (b"Origin", NDB_ORIGIN), (b"Access-Control-Request-Method", b"PUT")]))
    expect(p, r.status == 400 and r.body == b"Requested method is not allowed", "refused: %r" % r)
    std(r, p, cors=False, defaults=VAULT_DEFAULTS)
    report("v preflight answers carry DefaultHeaders (DefaultHeaders wraps Cors)", p)

    p = []
    blob = os.urandom(5 * 1024 * 1024)
    r = one(port, req(b"POST", b"/v1/kyc/submissions", [], blob))
    expect(p, r.status == 200 and r.body == blob, "5 MiB echo: status %d len %d" % (r.status, len(r.body)))
    report("v 5 MiB body under MAX_BODY_BYTES", p)


# ---------------------------------------------------------------------------
# curl.


def curl_cases(port):
    base = "http://127.0.0.1:%d" % port

    def run(args):
        out = subprocess.run(["/usr/bin/curl", "-s", "--max-time", "20"] + args, capture_output=True)
        return out.returncode, out.stdout

    p = []
    rc, out = run(["-o", "/dev/null", "-w", "%{http_code}", base + "/healthz"])
    expect(p, rc == 0 and out == b"200", "healthz %r %r" % (rc, out))
    rc, out = run(["-o", "/dev/null", "-w", "%{http_code}", "-X", "POST", base + "/healthz"])
    expect(p, out == b"404", "POST healthz %r" % out)
    rc, out = run(["-H", "Content-Type: application/json", "--data-binary", '{"c":1}', base + "/v1/auth/session"])
    expect(p, out == b'{"c":1}', "json echo %r" % out)
    rc, out = run(["-i", "--http1.0", base + "/healthz"])
    expect(p, out.startswith(b"HTTP/1.0 200"), "http1.0 %r" % out[:40])
    rc, out = run(["-i", "-X", "OPTIONS", "-H", "Origin: https://niue-gateway.soramitsu.io",
                   "-H", "Access-Control-Request-Method: PUT", base + "/v1/niue/retail-limit-policy"])
    expect(p, out.startswith(b"HTTP/1.1 200") and b"access-control-allow-origin: https://niue-gateway.soramitsu.io"
           in out, "preflight %r" % out[:200])
    rc, out = run(["-N", base + "/__demo/stream?n=50&size=1000"])
    expect(p, len(out) == 50000, "stream %d bytes" % len(out))
    rc, out = run(["-H", "Transfer-Encoding: chunked", "-X", "PUT", "--data-binary", "x" * 3000,
                   base + "/v1/niue/retail-limit-policy"])
    expect(p, out == b"x" * 3000, "chunked upload %d" % len(out))
    rc, out = run(["-o", "/dev/null", "-w", "%{http_code} %{num_connects}",
                   base + "/healthz", base + "/nope", base + "/healthz"])
    expect(p, out == b"200 1404 0200 0", "reuse %r" % out)
    report("curl gateway: status codes, JSON, HTTP/1.0, preflight, stream, chunked upload, connection reuse", p)


# ---------------------------------------------------------------------------
# Concurrency and graceful stop.


def concurrency(port, threads=64, each=50):
    errors = []

    def worker(k):
        try:
            c = Conn(port)
            for i in range(each):
                body = b'{"k":%d,"i":%d}' % (k, i)
                c.send(req(b"POST", b"/v1/auth/session", [(b"Content-Type", b"application/json")], body))
                r = c.response()
                if r.status != 200 or r.body != body:
                    errors.append("worker %d request %d: %r" % (k, i, r))
                    return
            c.close()
        except Exception as e:  # noqa: BLE001 - reported as a failure
            errors.append("worker %d: %r" % (k, e))

    ts = [threading.Thread(target=worker, args=(k,)) for k in range(threads)]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    report("g %d concurrent keep-alive connections x %d JSON echoes" % (threads, each), errors[:5])


def graceful(srv):
    p = []
    port = srv.port
    idle = Conn(port)
    idle.send(req(b"GET", b"/healthz"))
    idle.response()
    slow = Conn(port)
    slow.send(req(b"GET", b"/__demo/slow?ms=2000"))
    time.sleep(0.3)
    stopper = Conn(port)
    stopper.send(req(b"POST", b"/__demo/stop"))
    r = stopper.response()
    expect(p, r.status == 200 and r.body == b"stopping" and r.get(b"connection") == b"close", "stop %r" % r)
    rs = slow.response()
    expect(p, rs.status == 200 and rs.body == b"slow done", "in-flight request %r" % rs)
    expect(p, rs.get(b"connection") == b"close", "in-flight answered with connection: close")
    expect(p, idle.at_eof(2.0), "idle keep-alive connection not closed on stop")
    try:
        out, _ = srv.proc.communicate(timeout=40)
    except subprocess.TimeoutExpired:
        srv.proc.kill()
        out, _ = srv.proc.communicate()
        p.append("server did not exit")
    expect(p, srv.proc.returncode == 0 and b"stopped graceful true" in out, "exit %r %r" % (srv.proc.returncode, out))
    try:
        Conn(port).close()
        p.append("still accepting after stop")
    except OSError:
        pass
    for c in (idle, slow, stopper):
        c.close()
    report("g graceful stop: in-flight finished, idle closed, exit 0", p)
    print("   ", out.decode().strip().splitlines()[-1] if out else "")


def main():
    for mode, cases in [("g", gateway_cases), ("c", core_cases), ("v", vault_cases)]:
        srv = Server(mode)
        try:
            cases(srv.port)
            if mode == "g":
                curl_cases(srv.port)
                concurrency(srv.port)
        except Exception as e:  # noqa: BLE001 - reported as a failure
            report("%s driver crashed" % mode, ["%r" % e])
        rc, out = srv.stop()
        p = []
        expect(p, rc == 0 and b"stopped graceful true" in out, "exit %r %r" % (rc, out))
        report("%s server stopped cleanly" % mode, p)
        print("   ", out.decode().strip().splitlines()[-1] if out else "")
    graceful(Server("g"))
    print("passed %d, failed %d" % (RESULTS["pass"], RESULTS["fail"]))
    if FAILURES:
        print("failed:", "; ".join(FAILURES))
    sys.exit(0 if RESULTS["fail"] == 0 else 1)


if __name__ == "__main__":
    main()
