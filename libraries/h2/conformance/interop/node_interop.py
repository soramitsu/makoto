"""Interop: the h2 client engine against a real HTTP/2 server (Node's http2 module, which is
built on nghttp2), over loopback.

Usage:
  K=/path/to/kamotsu
  $K --package conformance/harness build
  python3.12 -B conformance/interop/node_interop.py [--tls] [--bin PATH]

The engine runs inside the conformance harness; this script only moves octets between the
harness and a TCP socket (with --tls, a TLS 1.3 socket from Python's ssl module with ALPN
"h2" and a client certificate, keys generated locally with openssl under target/ and
deleted afterwards). The server logs every request it decodes, so the request header
blocks the engine encodes are checked by nghttp2's decoder, and the responses (headers,
DATA, gRPC trailers, RST_STREAM, PING, SETTINGS, GOAWAY) by the engine. Every octet the
engine writes also goes through engine.ClientChecker. Exit status 1 on any failure.
"""

import argparse
import json
import os
import random
import shutil
import socket
import ssl
import subprocess
import sys
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

import engine  # noqa: E402
from engine import (Client, Harness, HEADERS, TRAILERS, DATA, RESET, GOAWAY, PONG,  # noqa: E402
                    STREAM_ERROR, CONN_ERROR, CLOSED, SENT, SEND_BLOCKED, SEND_CLOSED)

NODE = "/opt/homebrew/bin/node"
OPENSSL = "/opt/homebrew/bin/openssl"
LIBRARY = HERE.parent.parent


def make_certs(d):
    d.mkdir(parents=True, exist_ok=True)

    def run(*args):
        subprocess.run([OPENSSL, *args], cwd=d, check=True, capture_output=True)

    ec = ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes"]
    run("req", "-x509", *ec, "-keyout", "ca.key", "-out", "ca.pem", "-days", "1",
        "-subj", "/CN=h2-interop-test-ca")
    for name, cn, usage, san in [("server", "localhost", "serverAuth",
                                  "subjectAltName=DNS:localhost,IP:127.0.0.1\n"),
                                 ("client", "h2-interop-test-client", "clientAuth", "")]:
        (d / (name + ".ext")).write_text(san + "extendedKeyUsage=%s\n" % usage)
        run("req", *ec, "-keyout", name + ".key", "-out", name + ".csr", "-subj", "/CN=" + cn)
        run("x509", "-req", "-in", name + ".csr", "-CA", "ca.pem", "-CAkey", "ca.key",
            "-CAcreateserial", "-out", name + ".pem", "-days", "1", "-extfile", name + ".ext")


class Node:
    def __init__(self, cert_dir=None):
        args = [NODE, str(HERE / "node_server.js")] + ([str(cert_dir)] if cert_dir else [])
        self.p = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        first = json.loads(self.p.stdout.readline())
        self.port = first["port"]
        self.log = []
        self.t = threading.Thread(target=self.read, daemon=True)
        self.t.start()

    def read(self):
        for line in self.p.stdout:
            self.log.append(json.loads(line))

    def stop(self):
        self.p.terminate()
        self.p.wait(timeout=10)


class Session:
    def __init__(self, c, sock):
        self.c = c
        self.sock = sock
        self.streams = {}
        self.events = []
        self.closed = False

    def stream(self, s):
        return self.streams.setdefault(s, dict(headers=None, data=bytearray(), trailers=None,
                                               done=False, reset=None))

    def pump(self, until, timeout=20.0):
        deadline = time.time() + timeout
        while True:
            out = self.c.flush()
            if out:
                self.sock.sendall(out)
            if until():
                return True
            if self.closed:
                return False
            left = deadline - time.time()
            if left <= 0:
                return False
            self.sock.settimeout(min(left, 0.5))
            try:
                data = self.sock.recv(65536)
            except socket.timeout:
                continue
            if not data:
                self.closed = True
                continue
            events, _ = self.c.step(data)
            for e in events:
                self.events.append(e)
                if e.kind in (HEADERS, TRAILERS, DATA):
                    st = self.stream(e.stream)
                    if e.kind == HEADERS:
                        st["headers"] = e.fields
                    elif e.kind == TRAILERS:
                        st["trailers"] = e.fields
                    else:
                        st["data"] += e.data
                    if e.es:
                        st["done"] = True
                elif e.kind in (RESET, STREAM_ERROR):
                    st = self.stream(e.stream)
                    st["reset"] = e.code
                    st["done"] = True
                elif e.kind in (CONN_ERROR, CLOSED):
                    self.closed = True

    def upload(self, s, body, timeout=20.0):
        """Sends `body` on stream `s` with END_STREAM, waiting for window updates."""
        sent = 0
        deadline = time.time() + timeout
        while True:
            code, n, out = self.c.data(s, body[sent:], end_stream=True)
            if code == SENT:
                self.sock.sendall(out)
                sent += n
                if sent == len(body):
                    return True
                continue
            if code != SEND_BLOCKED or time.time() > deadline:
                return False
            before = len(self.events)
            self.pump(lambda: len(self.events) > before, timeout=max(0.1, deadline - time.time()))


def grpc_message(payload):
    return b"\x00" + len(payload).to_bytes(4, "big") + payload


def run_interop(binary, tls, rep):
    cat = "interop-tls" if tls else "interop-h2c"
    cert_dir = LIBRARY / "target" / "interop-certs"
    if tls:
        if cert_dir.exists():
            shutil.rmtree(cert_dir)
        make_certs(cert_dir)
    node = Node(cert_dir if tls else None)
    h = Harness(binary)
    raw = socket.create_connection(("127.0.0.1", node.port))
    sock = raw
    try:
        if tls:
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
            ctx.minimum_version = ssl.TLSVersion.TLSv1_3
            ctx.load_verify_locations(str(cert_dir / "ca.pem"))
            ctx.load_cert_chain(str(cert_dir / "client.pem"), str(cert_dir / "client.key"))
            ctx.set_alpn_protocols(["h2"])
            sock = ctx.wrap_socket(raw, server_hostname="localhost")
            rep.check(cat, sock.selected_alpn_protocol() == "h2" and sock.version() == "TLSv1.3",
                      "alpn %r version %r" % (sock.selected_alpn_protocol(), sock.version()))
        c = Client(h, 65535, 1 << 20, 16384)
        ses = Session(c, sock)
        scheme = b"https" if tls else b"http"
        authority = b"127.0.0.1:%d" % node.port
        rng = random.Random(3)

        def req(path, extra=()):
            return [(b":method", b"POST"), (b":scheme", scheme), (b":path", path),
                    (b":authority", authority), (b"content-type", b"application/grpc"),
                    (b"te", b"trailers"), (b"user-agent", b"makoto-h2/0.1")] + list(extra)

        sent_requests = {}

        def open_(path, extra=(), end_stream=False):
            fields = req(path, extra)
            code, s, out = c.request(fields, end_stream)
            rep.check(cat, code == SENT, "request %s refused %d" % (path, code))
            if code == SENT:
                sock.sendall(out)
                sent_requests[s] = fields
            return s

        # Handshake
        ok = ses.pump(lambda: any(e.kind == engine.SETTINGS for e in ses.events), 10)
        rep.check(cat, ok, "no server SETTINGS")
        # Concurrent echo calls with varied metadata (Huffman-coded and raw strings).
        echoes = {}
        for i in range(8):
            meta = [(b"x-call", b"%d" % i), (b"x-blob", bytes(rng.randrange(33, 127) for _ in range(rng.randint(0, 3000)))),
                    (b"grpc-timeout", b"10S")]
            s = open_(b"/echo", meta)
            body = grpc_message(bytes(rng.randrange(256) for _ in range(rng.choice([0, 10, 1000, 20000]))))
            echoes[s] = body
        for s, body in echoes.items():
            rep.check(cat, ses.upload(s, body), "upload on %d" % s)
        ok = ses.pump(lambda: all(ses.stream(s)["done"] for s in echoes))
        for s, body in echoes.items():
            st = ses.stream(s)
            good = (ok and st["headers"] and st["headers"][0] == (b":status", b"200")
                    and bytes(st["data"]) == body and st["trailers"]
                    and (b"grpc-status", b"0") in st["trailers"])
            rep.check(cat + "/echo", good, "stream %d headers %r trailers %r data %d/%d"
                      % (s, st["headers"], st["trailers"], len(st["data"]), len(body)))
        # A response far larger than the receive windows.
        s = open_(b"/big/1000000", end_stream=True)
        ok = ses.pump(lambda: ses.stream(s)["done"], 30)
        want = bytes(i % 251 for i in range(1000000))
        rep.check(cat + "/big", ok and bytes(ses.stream(s)["data"]) == want
                  and (b"grpc-status", b"0") in (ses.stream(s)["trailers"] or []),
                  "big got %d" % len(ses.stream(s)["data"]))
        # An upload far larger than the send windows.
        s = open_(b"/sink")
        rep.check(cat + "/sink", ses.upload(s, bytes(300000)), "sink upload")
        ok = ses.pump(lambda: ses.stream(s)["done"])
        rep.check(cat + "/sink", ok and bytes(ses.stream(s)["data"]) == b"300000", "sink got %r"
                  % bytes(ses.stream(s)["data"][:20]))
        # Server reset
        s = open_(b"/cancel")
        ok = ses.pump(lambda: ses.stream(s)["reset"] is not None)
        rep.check(cat + "/cancel", ok and ses.stream(s)["reset"] == 8 and ses.stream(s)["headers"],
                  "cancel %r" % ses.stream(s))
        # Server PING
        s = open_(b"/ping", end_stream=True)
        ok = ses.pump(lambda: ses.stream(s)["done"])
        pongs = [x for x in node.log if x.get("event") == "pong"]
        rep.check(cat + "/ping", ok and bytes(ses.stream(s)["data"]) == b"pinged" and pongs
                  and pongs[-1]["error"] is None and pongs[-1]["payload"] == "nodeping", "ping %r" % pongs)
        # Server SETTINGS change, then an upload with larger frames.
        s = open_(b"/settings", end_stream=True)
        ok = ses.pump(lambda: ses.stream(s)["done"])
        acked = [x for x in node.log if x.get("event") == "settings-acked"]
        rep.check(cat + "/settings", ok and acked and acked[-1]["error"] is None, "settings %r" % acked)
        rep.check(cat + "/settings", c.chk.peer_max_frame == 20000 and c.chk.server_initial == 100000,
                  "checker saw %d %d" % (c.chk.peer_max_frame, c.chk.server_initial))
        s = open_(b"/sink")
        rep.check(cat + "/sink-after-settings", ses.upload(s, bytes(250000)), "upload")
        ok = ses.pump(lambda: ses.stream(s)["done"])
        big_frames = [f for f in c.chk.frames if f[0] == 0 and f[3] > 16384]
        rep.check(cat + "/sink-after-settings", ok and bytes(ses.stream(s)["data"]) == b"250000" and big_frames,
                  "got %r, %d frames above 16384" % (bytes(ses.stream(s)["data"][:20]), len(big_frames)))
        # Our PING
        rep.check(cat + "/our-ping", c.ping(b"mkt-ping"), "ping refused")
        ok = ses.pump(lambda: any(e.kind == PONG for e in ses.events))
        rep.check(cat + "/our-ping", ok, "no PONG")
        # Trailers-only gRPC error
        s = open_(b"/fail", end_stream=True)
        ok = ses.pump(lambda: ses.stream(s)["done"])
        hd = ses.stream(s)["headers"] or []
        rep.check(cat + "/fail", ok and (b"grpc-status", b"13") in hd and ses.stream(s)["trailers"] is None,
                  "fail %r" % hd)
        # GOAWAY from the server
        s = open_(b"/goaway", end_stream=True)
        ok = ses.pump(lambda: any(e.kind == GOAWAY for e in ses.events))
        gw = [e for e in ses.events if e.kind == GOAWAY]
        rep.check(cat + "/goaway", ok and gw and gw[0].code == 0 and gw[0].data == b"bye"
                  and gw[0].stream == s, "goaway %r" % gw)
        code, _, _ = c.request(req(b"/echo"))
        rep.check(cat + "/goaway", code == SEND_CLOSED, "request after GOAWAY %d" % code)
        c.goaway(0)
        sock.sendall(c.flush())
        time.sleep(0.3)
        # nghttp2 decoded every request exactly as encoded.
        logged = {x["id"]: x["headers"] for x in node.log if x.get("event") == "request"}
        for s, fields in sent_requests.items():
            got = logged.get(s)
            want = {n.decode(): v.decode() for n, v in fields}
            have = {k: v for k, v in (got or {}).items() if not k.startswith("[")}
            rep.check(cat + "/request-headers", have == want,
                      "stream %d: node saw %r" % (s, {k: have.get(k) for k in list(want)[:4]}))
        bad = [x for x in node.log if x.get("event") in ("session-error", "frame-error", "stream-error")
               or (x.get("event") == "goaway-received" and x.get("code"))]
        rep.check(cat + "/server-errors", not bad, "server reported %r" % bad[:3])
        if tls:
            sess = [x for x in node.log if x.get("event") == "session"]
            rep.check(cat + "/mtls", sess and sess[0].get("alpn") == "h2" and sess[0].get("authorized")
                      and sess[0].get("client_cn") == "h2-interop-test-client"
                      and sess[0].get("protocol") == "TLSv1.3", "session %r" % sess)
        rep.check(cat + "/client-output", not c.chk.errors, "; ".join(c.chk.errors))
    finally:
        try:
            sock.close()
        except OSError:
            pass
        h.close()
        node.stop()
        if tls and cert_dir.exists():
            shutil.rmtree(cert_dir)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tls", action="store_true")
    ap.add_argument("--bin", default=os.environ.get("H2_HARNESS", str(engine.DEFAULT_BIN)))
    args = ap.parse_args()
    rep = engine.Report()
    run_interop(Path(args.bin), args.tls, rep)
    bad = 0
    for cat in sorted(rep.counts):
        good, b = rep.counts[cat]
        bad += b
        print("%-40s %4d pass %3d fail" % (cat, good, b))
    for f in rep.failures:
        print("FAIL", f)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
