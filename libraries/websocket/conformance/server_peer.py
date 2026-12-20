#!/opt/homebrew/bin/python3.12
"""Conformance of the Makoto WebSocket server against an independent Python peer.

usage: server_peer.py PATH_TO_SERVER_BINARY [SEED] [RANDOM_CASES] [MODE] [PKI_DIR]

MODE is passed to the server: 0 actix-http handshake rules, 1 the same with echoes
sent in 7-byte fragments, 2 the strict RFC 6455 handshake rules, 3 only the
read-deadline cases (the server ticks every 300 ms and must resume), 4 the
actix_web front (actix_web reads the request and writes the 101; the handshake-rule
cases are replaced by actix_web cases). With PKI_DIR
(made by libraries/tokio/conformance/make_certs.sh) every case runs over TLS (wss):
the server gets PKI_DIR/server.pem and server.key, the peer trusts PKI_DIR/ca.pem.

Starts the server (sequential, one connection per case) and runs: the opening
handshake cases (actix-http 3.18.12 `verify_handshake` rules and responses), the
frame cases (echo, sizes at every length-form boundary, fragmentation, ping/pong,
the closing handshake), the malformed-frame corpus (each must end in the RFC 6455
close code the server owes, then the TCP close), and random cases (random messages,
masks, fragmentation and TCP chunking; random byte strings as text, judged against
Python's UTF-8 decoder). Each server line is checked against the expected outcome too.
"""
import os
import random
import socket
import struct
import subprocess
import sys
import time

import wsref
from wsref import frame, Conn

KEY = b"dGhlIHNhbXBsZSBub25jZQ=="
ACCEPT = b"s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
MAX_FRAME = 65536
MAX_MESSAGE = 1048576
ECHO_PIECES = False  # MODE 1: the server echoes in 7-byte frames


def request(fields, method=b"GET", target=b"/kyc/status/ws", version=b"HTTP/1.1"):
    out = method + b" " + target + b" " + version + b"\r\n"
    for name, value in fields:
        out += name + b": " + value + b"\r\n"
    return out + b"\r\n"


GOOD = [
    (b"Host", b"127.0.0.1"),
    (b"Upgrade", b"websocket"),
    (b"Connection", b"Upgrade"),
    (b"Sec-WebSocket-Key", KEY),
    (b"Sec-WebSocket-Version", b"13"),
]


def without(name):
    return [f for f in GOOD if f[0].lower() != name.lower()]


def replace(name, value):
    return [(n, value if n.lower() == name.lower() else v) for n, v in GOOD]


class Case:
    def __init__(self, name, run, expect_line):
        self.name = name
        self.run = run
        self.expect_line = expect_line  # prefix the server's line must start with (after "conn I ")


TLS = None  # an ssl.SSLContext trusting the test CA when the server runs wss


def connect(port):
    s = socket.create_connection(("127.0.0.1", port), timeout=10)
    s.settimeout(10)
    if TLS is not None:
        s = TLS.wrap_socket(s, server_hostname="localhost")
    return s


def handshake(port, extra=b""):
    s = connect(port)
    s.sendall(request(GOOD) + extra)
    raw = wsref.read_head(s)
    status, fields, rest = wsref.parse_head(raw)
    assert status == "HTTP/1.1 101 Switching Protocols", status
    d = {n.lower(): v for n, v in fields}
    assert d.get("sec-websocket-accept") == ACCEPT.decode(), fields
    assert d.get("upgrade", "").lower() == "websocket", fields
    assert d.get("connection", "").lower() == "upgrade", fields
    assert "sec-websocket-extensions" not in d and "sec-websocket-protocol" not in d, fields
    c = Conn(s, client=True)
    c.buf = rest
    return c


def refusal(port, req, status_line, extra_field=None):
    s = connect(port)
    s.sendall(req)
    raw = wsref.read_head(s)
    status, fields, rest = wsref.parse_head(raw)
    d = {n.lower(): v for n, v in fields}
    assert status == status_line, (status, status_line)
    assert d.get("content-length") == "0", fields
    if extra_field:
        assert d.get(extra_field[0]) == extra_field[1], fields
    s.close()


def expect_close(c, code, then_eof=True):
    op, payload, frames = c.read_message()
    assert op == 8, ("expected close", op, payload)
    got = struct.unpack(">H", payload[:2])[0] if len(payload) >= 2 else None
    assert got == code, ("close code", got, code, payload)
    assert not frames[-1][3], "server frames must not be masked"
    if then_eof:
        assert c.at_eof(allow_reset=True), "server did not close the TCP stream"


def echo_case(sizes, op=2, pieces=1, chunk=None, seed=0):
    def run(port):
        rng = random.Random(seed)
        c = handshake(port)
        for n in sizes:
            data = rng.randbytes(n) if op == 2 else bytes(rng.choice(b"abcdefghij") for _ in range(n))
            wire = b""
            if pieces <= 1 or n == 0:
                wire = frame(op, data, True, os.urandom(4))
            else:
                step = min(MAX_FRAME, max(1, -(-n // pieces)))
                at = 0
                first = True
                while at < n:
                    nxt = min(n, at + step)
                    wire += frame(op if first else 0, data[at:nxt], nxt == n, os.urandom(4))
                    first = False
                    at = nxt
            if chunk:
                for i in range(0, len(wire), chunk):
                    c.send(wire[i:i + chunk])
            else:
                c.send(wire)
            gop, got, frames = c.read_message()
            assert gop == op and got == data, ("echo mismatch", n, gop, len(got))
            assert all(not f[3] for f in frames), "server frames must not be masked"
            want = max(1, -(-n // 7)) if ECHO_PIECES else 1
            assert len(frames) == want, ("echo frames", n, len(frames), want)
        c.send_frame(8, struct.pack(">H", 1000) + b"bye")
        op8, payload, _ = c.read_message()
        assert op8 == 8 and payload == struct.pack(">H", 1000) + b"bye", payload
        assert c.at_eof()
    return run


def malformed(wire, code, after_handshake=True, prefix=b""):
    def run(port):
        c = handshake(port)
        try:
            c.send(prefix + wire)
        except (BrokenPipeError, ConnectionResetError):
            # The server fails the connection on the first bad header and may close
            # before a long frame is fully sent; its close frame is still buffered.
            pass
        expect_close(c, code)
    return run


def build_cases(mode):
    cases = []
    add = lambda name, run, line: cases.append(Case(name, run, line))

    # Opening handshake: actix-http verify_handshake order and responses.
    add("handshake/valid-101", echo_case([5], op=1), "close 1000")
    if mode == 4:
        # actix_web front: actix_web parses the head; the vault answers a refused
        # handshake with its JSON 400 through actix_web.
        def actix_refusal(req, code):
            def run(port):
                s = connect(port)
                s.sendall(req)
                raw = wsref.read_head(s)
                status, fields, rest = wsref.parse_head(raw)
                d = {n.lower(): v for n, v in fields}
                assert status == "HTTP/1.1 400 Bad Request", status
                assert d.get("content-type") == "application/json", fields
                n = int(d.get("content-length", "-1"))
                while len(rest) < n:
                    chunk = s.recv(65536)
                    if not chunk:
                        break
                    rest += chunk
                assert rest == b'{"code":"WEBSOCKET_UPGRADE_REQUIRED","message":"websocket upgrade required"}', rest
                s.close()
            return run
        add("actix/no-upgrade-json-400", actix_refusal(request(without(b"Upgrade")), -2), "handshake -2")
        add("actix/version-12-json-400", actix_refusal(request(replace(b"Sec-WebSocket-Version", b"12")), -5), "handshake -5")

        def actix_101_fields(port):
            s = connect(port)
            s.sendall(request(GOOD))
            raw = wsref.read_head(s)
            status, fields, rest = wsref.parse_head(raw)
            d = {n.lower(): v for n, v in fields}
            assert status == "HTTP/1.1 101 Switching Protocols", status
            assert d.get("sec-websocket-accept") == ACCEPT.decode() and d.get("upgrade") == "websocket", fields
            assert d.get("connection", "").lower() == "upgrade" and "date" in d, fields
            assert "content-length" not in d, fields
            c = Conn(s, client=True)
            c.buf = rest
            c.send_frame(8, struct.pack(">H", 1000))
            op, payload, _ = c.read_message()
            assert op == 8
            assert c.at_eof()
        add("actix/101-from-actix-web", actix_101_fields, "close 1000")

        def actix_pipelined_bulk(port):
            # Frames sent with the head land in actix_web's State; they must come
            # out first and in order (take_buffered_into), then the stream.
            rng = random.Random(9)
            msgs = [rng.randbytes(rng.randint(0, 900)) for _ in range(6)]
            wire = b"".join(frame(2, m, True, os.urandom(4)) for m in msgs)
            c = handshake(port, extra=wire)
            for m in msgs:
                op, data, _ = c.read_message()
                assert op == 2 and data == m, ("pipelined echo", len(data), len(m))
            c.send_frame(2, b"after")
            op, data, _ = c.read_message()
            assert op == 2 and data == b"after"
            c.send_frame(8, struct.pack(">H", 1000))
            op, _, _ = c.read_message()
            assert op == 8
            assert c.at_eof()
        add("actix/frames-with-the-head", actix_pipelined_bulk, "close 1000")
    else:
        add("handshake/post-405", lambda p: refusal(p, request(GOOD, method=b"POST"),
            "HTTP/1.1 405 Method Not Allowed", ("allow", "GET")), "handshake -1")
        add("handshake/no-upgrade", lambda p: refusal(p, request(without(b"Upgrade")),
            "HTTP/1.1 400 No WebSocket Upgrade header found"), "handshake -2")
        add("handshake/upgrade-h2c", lambda p: refusal(p, request(replace(b"Upgrade", b"h2c")),
            "HTTP/1.1 400 No WebSocket Upgrade header found"), "handshake -2")
        add("handshake/no-connection", lambda p: refusal(p, request(without(b"Connection")),
            "HTTP/1.1 400 No Connection upgrade"), "handshake -3")
        add("handshake/connection-keepalive", lambda p: refusal(p, request(replace(b"Connection", b"keep-alive")),
            "HTTP/1.1 400 No Connection upgrade"), "handshake -3")
        add("handshake/no-version", lambda p: refusal(p, request(without(b"Sec-WebSocket-Version")),
            "HTTP/1.1 400 WebSocket version header is required"), "handshake -4")
        add("handshake/version-12", lambda p: refusal(p, request(replace(b"Sec-WebSocket-Version", b"12")),
            "HTTP/1.1 400 Unsupported WebSocket version"), "handshake -5")
        add("handshake/no-key", lambda p: refusal(p, request(without(b"Sec-WebSocket-Key")),
            "HTTP/1.1 400 Handshake error"), "handshake -6")

        def accepted(fields, key=KEY):
            def run(port):
                s = connect(port)
                s.sendall(request(fields))
                raw = wsref.read_head(s)
                status, hf, rest = wsref.parse_head(raw)
                assert status == "HTTP/1.1 101 Switching Protocols", status
                d = {n.lower(): v for n, v in hf}
                assert d.get("sec-websocket-accept") == wsref.accept_for(key).decode(), hf
                c = Conn(s, client=True)
                c.buf = rest
                c.send_frame(8, b"")
                op, payload, _ = c.read_message()
                assert op == 8 and payload == b"", payload
                assert c.at_eof()
            return run

        # Accepted by both rule sets (a token list contains the token).
        add("handshake/upgrade-list", accepted(replace(b"Upgrade", b"WebSocket, foo")), "close 0")
        add("handshake/connection-list", accepted(replace(b"Connection", b"keep-alive, Upgrade")), "close 0")
        two_keys = GOOD + [(b"Sec-WebSocket-Key", b"AAAAAAAAAAAAAAAAAAAAAA==")]
        http10 = request(GOOD, version=b"HTTP/1.0")
        if mode != 2:
            # actix-http accepts these: substring tests, versions 7 and 8, any key
            # text, the first of two keys (the accept is checked in `accepted`).
            add("handshake/upgrade-substring", accepted(replace(b"Upgrade", b"websocketx")), "close 0")
            add("handshake/version-8", accepted(replace(b"Sec-WebSocket-Version", b"8")), "close 0")
            add("handshake/version-7", accepted(replace(b"Sec-WebSocket-Version", b"7")), "close 0")
            add("handshake/short-key", accepted(replace(b"Sec-WebSocket-Key", b"abc"), b"abc"), "close 0")
            add("handshake/two-keys-first-wins", accepted(two_keys), "close 0")
        else:
            # The strict RFC 6455 rules (`strict = true`).
            add("handshake/upgrade-substring", lambda p: refusal(p, request(replace(b"Upgrade", b"websocketx")),
                "HTTP/1.1 400 No WebSocket Upgrade header found"), "handshake -2")
            add("handshake/version-8", lambda p: refusal(p, request(replace(b"Sec-WebSocket-Version", b"8")),
                "HTTP/1.1 400 Unsupported WebSocket version"), "handshake -5")
            add("handshake/version-7", lambda p: refusal(p, request(replace(b"Sec-WebSocket-Version", b"7")),
                "HTTP/1.1 400 Unsupported WebSocket version"), "handshake -5")
            add("handshake/short-key", lambda p: refusal(p, request(replace(b"Sec-WebSocket-Key", b"abc")),
                "HTTP/1.1 400 Handshake error"), "handshake -6")
            add("handshake/key-not-16-bytes", lambda p: refusal(p, request(replace(b"Sec-WebSocket-Key", b"dGhlIHNhbXBsZSBub25jZQ!!")),
                "HTTP/1.1 400 Handshake error"), "handshake -6")
            add("handshake/two-keys", lambda p: refusal(p, request(two_keys),
                "HTTP/1.1 400 Handshake error"), "handshake -6")
            add("handshake/http-1.0", lambda p: refusal(p, http10, "HTTP/1.1 400 Handshake error"), "handshake -7")

        def bad_head(port):
            s = connect(port)
            s.sendall(b"GET / HTTP/1.1\r\nBad Header\r\n\r\n")
            s.settimeout(10)
            got = s.recv(1024)
            assert got == b"", got
        add("handshake/malformed-head", bad_head, "handshake -65")

    def pipelined(port):
        c = handshake(port, extra=frame(1, b"early", True, os.urandom(4)))
        op, data, _ = c.read_message()
        assert op == 1 and data == b"early", data
        c.send_frame(8, struct.pack(">H", 1001))
        op, payload, _ = c.read_message()
        assert op == 8 and payload == struct.pack(">H", 1001)
        assert c.at_eof()
    add("handshake/frame-in-same-packet", pipelined, "close 1001")

    # The transport ends or fails before a frame is complete: `read_event` answers
    # with the I/O error and len 0 (no frame length goes with an error; the bytes a
    # header still needed once leaked into len here).
    def ends(prefix, reset=False):
        def run(port):
            c = handshake(port)
            if prefix:
                c.send(prefix)
            if reset:
                # SO_LINGER 0: close sends RST (an SSLSocket's close sends no close_notify).
                c.s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                c.s.close()
                return
            if TLS is not None:
                c.s = c.s.unwrap()
            c.s.shutdown(socket.SHUT_WR)
            assert c.at_eof()
        return run
    add("transport/eof-right-after-handshake", ends(b""), "io -61 msgs 0 len 0")
    add("transport/eof-after-one-header-byte", ends(b"\x82"), "io -61 msgs 0 len 0")
    add("transport/eof-inside-extended-length", ends(frame(2, b"x" * 300, True, os.urandom(4))[:3]), "io -61 msgs 0 len 0")
    add("transport/eof-inside-mask", ends(frame(2, b"x" * 300, True, os.urandom(4))[:6]), "io -61 msgs 0 len 0")
    add("transport/reset-inside-payload", ends(frame(2, b"x" * 300, True, os.urandom(4))[:100], reset=True), "io -62 msgs 0 len 0")

    # Echo across every length form and fragmentation.
    add("frames/text-hello", echo_case([5], op=1), "close 1000")
    add("frames/binary-boundaries", echo_case([0, 1, 125, 126, 127, 65535, 65536]), "close 1000")
    add("frames/text-fragmented", echo_case([10, 1000, 70000, 300000], op=1, pieces=5), "close 1000")
    add("frames/binary-1MiB-in-16", echo_case([MAX_MESSAGE], pieces=16), "close 1000")
    add("frames/byte-by-byte", echo_case([3, 200], op=1, pieces=3, chunk=1), "close 1000")

    def ping_pong(port):
        c = handshake(port)
        c.send_frame(9, b"are you there")
        op, data, frames = c.read_message()
        assert op == 10 and data == b"are you there", (op, data)
        c.send_frame(10, b"unsolicited")
        c.send_frame(1, b"still here")
        op, data, _ = c.read_message()
        assert op == 1 and data == b"still here"
        c.send_frame(9, b"")
        op, data, _ = c.read_message()
        assert op == 10 and data == b""
        c.send_frame(8, struct.pack(">H", 1000))
        op, data, _ = c.read_message()
        assert op == 8
        assert c.at_eof()
    add("frames/ping-pong", ping_pong, "close 1000")

    def ping_inside_fragments(port):
        c = handshake(port)
        c.send_frame(1, b"Hel", fin=False)
        c.send_frame(9, b"x")
        c.send_frame(0, b"lo", fin=True)
        op, data, _ = c.read_message()
        assert op == 10 and data == b"x", (op, data)
        op, data, _ = c.read_message()
        assert op == 1 and data == b"Hello", (op, data)
        c.send_frame(8, b"")
        op, data, _ = c.read_message()
        assert op == 8 and data == b""
        assert c.at_eof()
    add("frames/ping-between-fragments", ping_inside_fragments, "close 0")

    def utf8_split_ok(port):
        c = handshake(port)
        text = "κόσμε €𐍈".encode()
        c.send_frame(1, text[:1], fin=False)
        c.send_frame(0, text[1:9], fin=False)
        c.send_frame(0, text[9:], fin=True)
        op, data, _ = c.read_message()
        assert op == 1 and data == text
        c.send_frame(8, struct.pack(">H", 4000) + "fin ✓".encode())
        op, data, _ = c.read_message()
        assert op == 8 and data == struct.pack(">H", 4000) + "fin ✓".encode()
        assert c.at_eof()
    add("frames/utf8-split-across-fragments", utf8_split_ok, "close 4000")

    def close_1014(port):
        c = handshake(port)
        c.send_frame(8, struct.pack(">H", 1014))
        op, data, _ = c.read_message()
        assert op == 8 and data == struct.pack(">H", 1014)
        assert c.at_eof()
    add("close/1014-accepted-as-actix", close_1014, "close 1014")

    # Malformed-frame corpus: (name, wire, expected close code, expected server line).
    m = os.urandom
    corpus = [
        ("rsv1", frame(1, b"x", True, m(4), rsv=4), 1002, "error -1"),
        ("rsv2", frame(1, b"x", True, m(4), rsv=2), 1002, "error -1"),
        ("rsv3", frame(1, b"x", True, m(4), rsv=1), 1002, "error -1"),
        ("unmasked", frame(1, b"Hello"), 1002, "error -3"),
        ("ping-126", frame(9, b"p" * 126, True, m(4)), 1002, "error -6"),
        ("close-126", frame(8, struct.pack(">H", 1000) + b"r" * 124, True, m(4)), 1002, "error -6"),
        ("ping-not-fin", frame(9, b"p", False, m(4)), 1002, "error -5"),
        ("close-1-byte", frame(8, b"\x03", True, m(4)), 1002, "error -20"),
        ("close-invalid-utf8", frame(8, struct.pack(">H", 1000) + b"\xff", True, m(4)), 1007, "error -22"),
        ("text-invalid-utf8", frame(1, b"\xce\xba\xff", True, m(4)), 1007, "error -34"),
        ("text-surrogate", frame(1, b"\xed\xa0\x80", True, m(4)), 1007, "error -34"),
        ("text-overlong", frame(1, b"\xc0\xaf", True, m(4)), 1007, "error -34"),
        ("text-above-10ffff", frame(1, b"\xf4\x90\x80\x80", True, m(4)), 1007, "error -34"),
        ("text-truncated-at-fin", frame(1, b"ok\xe2\x82", True, m(4)), 1007, "error -34"),
        ("utf8-invalid-across-fragments", frame(1, b"\xce", False, m(4)) + frame(0, b"\x41", True, m(4)), 1007, "error -34"),
        ("utf8-fail-fast-in-first-fragment", frame(1, b"\xff", False, m(4)), 1007, "error -34"),
        ("continuation-without-start", frame(0, b"x", True, m(4)), 1002, "error -31"),
        ("text-inside-fragmented", frame(1, b"a", False, m(4)) + frame(1, b"b", True, m(4)), 1002, "error -32"),
        ("binary-inside-fragmented", frame(2, b"a", False, m(4)) + frame(2, b"b", True, m(4)), 1002, "error -32"),
        # Only the header and a few payload bytes: the server must refuse on the
        # header alone (sending the whole frame races the server's close).
        ("frame-over-limit", frame(2, b"z" * (MAX_FRAME + 1), True, m(4))[:24], 1009, "error -9"),
        ("length-not-minimal-16", frame(2, b"abcde", True, m(4), length_form=16), 1002, "error -7"),
        ("length-not-minimal-64", frame(2, b"a" * 300, True, m(4), length_form=64), 1002, "error -7"),
        ("length-msb-set", bytes([0x82, 0xFF, 0x80, 0, 0, 0, 0, 0, 0, 1]) + m(4), 1002, "error -8"),
    ]
    for op in [3, 4, 5, 6, 7, 11, 12, 13, 14, 15]:
        corpus.append(("opcode-%d" % op, frame(op, b"", True, m(4)), 1002, "error -2"))
    for code in [0, 999, 1004, 1005, 1006, 1015, 1016, 2999, 5000, 65535]:
        corpus.append(("close-code-%d" % code, frame(8, struct.pack(">H", code), True, m(4)), 1002, "error -21"))
    for name, wire, code, line in corpus:
        add("malformed/" + name, malformed(wire, code), line)

    def message_over_limit(port):
        c = handshake(port)
        piece = b"q" * 65536
        for i in range(16):
            c.send_frame(2, piece, fin=False) if i == 0 else c.send_frame(0, piece, fin=False)
        c.send_frame(0, b"!", fin=True)
        expect_close(c, 1009)
    add("malformed/message-over-limit", message_over_limit, "error -33")

    def truncated_then_eof(port):
        c = handshake(port)
        c.send(frame(2, b"abcdef", True, m(4))[:5])
        if TLS is not None:
            c.s = c.s.unwrap()  # close_notify: the TLS end of stream
        c.s.shutdown(socket.SHUT_WR)
        assert c.at_eof()
    add("malformed/truncated-then-eof", truncated_then_eof, "io -61")

    # UTF-8 boundaries (RFC 3629 table), each split at every byte across fragments;
    # the verdict is Python's decoder.
    edges = [b"\x7f", b"\xc2\x80", b"\xc1\xbf", b"\xdf\xbf", b"\xe0\xa0\x80", b"\xe0\x9f\xbf",
             b"\xed\x9f\xbf", b"\xed\xa0\x80", b"\xee\x80\x80", b"\xef\xbf\xbf", b"\xf0\x90\x80\x80",
             b"\xf0\x8f\xbf\xbf", b"\xf4\x8f\xbf\xbf", b"\xf4\x90\x80\x80", b"\xf5\x80\x80\x80",
             b"\xff", b"\x80", b"\xbf", b"\xc2", b"\xe2\x82", b"\xf0\x9f\x90"]
    for e in edges:
        data = b"a" + e + b"z"
        try:
            data.decode("utf-8")
            valid = True
        except UnicodeDecodeError:
            valid = False
        for cut in range(1, len(data)):
            add("utf8-edge/%s-cut%d" % (e.hex(), cut), utf8_case(data, [cut], valid),
                "close 1000" if valid else "error -34")

    def frames_after_close(port):
        c = handshake(port)
        c.send(frame(8, struct.pack(">H", 1000), True, m(4)) + frame(1, b"late", True, m(4)))
        op, data, _ = c.read_message()
        assert op == 8 and data == struct.pack(">H", 1000)
        assert c.at_eof()
    add("close/data-after-peer-close-ignored", frames_after_close, "close 1000")
    return cases


def read_skipping_ticks(c):
    """The next message that is not a `tick`, and how many ticks came first."""
    ticks = 0
    while True:
        op, data, frames = c.read_message()
        if op == 1 and data == b"tick":
            ticks += 1
            continue
        return op, data, ticks


def timeout_cases():
    """MODE 3: a read deadline passes inside a frame header, a payload and a
    fragmented message; the server sends `tick`s meanwhile and must resume."""
    cases = []
    m = os.urandom

    def resume(wire_parts, op, data):
        def run(port):
            c = handshake(port)
            for i, part in enumerate(wire_parts):
                c.send(part)
                if i + 1 < len(wire_parts):
                    time.sleep(0.8)
            gop, got, ticks = read_skipping_ticks(c)
            assert gop == op and got == data, ("resumed echo", gop, len(got))
            assert ticks >= len(wire_parts) - 1, ("ticks", ticks)
            c.send_frame(8, struct.pack(">H", 1000))
            gop, got, _ = read_skipping_ticks(c)
            assert gop == 8
            assert c.at_eof()
        return run

    big = os.urandom(300)
    w = frame(2, big, True, m(4))
    cases.append(Case("timeout/inside-length-field", resume([w[:3], w[3:]], 2, big), "close 1000"))
    cases.append(Case("timeout/inside-mask", resume([w[:6], w[6:]], 2, big), "close 1000"))
    cases.append(Case("timeout/inside-payload", resume([w[:100], w[100:200], w[200:]], 2, big), "close 1000"))
    text = "κόσμε".encode()
    f1 = frame(1, text[:3], False, m(4))
    f2 = frame(0, text[3:], True, m(4))
    cases.append(Case("timeout/between-fragments-mid-character", resume([f1, f2], 1, text), "close 1000"))
    cases.append(Case("timeout/inside-second-fragment", resume([f1 + f2[:4], f2[4:]], 1, text), "close 1000"))
    return cases


def random_cases(seed, count):
    cases = []
    rng = random.Random(seed)
    for k in range(count):
        s = rng.randrange(1 << 30)
        kind = rng.random()
        if kind < 0.5:
            sizes = [rng.choice([0, 1, 2, 125, 126, 127, 1000, 65535, 65536, rng.randrange(0, 200000)]) for _ in range(rng.randint(1, 6))]
            sizes = [min(x, MAX_MESSAGE) for x in sizes]
            pieces = rng.choice([1, 1, 2, 3, 7, 40])
            if pieces == 1:
                sizes = [min(x, MAX_FRAME) for x in sizes]
            chunk = rng.choice([None, None, 1, 3, 100, 4096])
            if chunk == 1:
                sizes = [min(x, 3000) for x in sizes]
            op = rng.choice([1, 2])
            cases.append(Case("random/echo-%d" % k, echo_case(sizes, op=op, pieces=pieces, chunk=chunk, seed=s), "close 1000"))
        else:
            data = random_text(random.Random(s))
            try:
                data.decode("utf-8")
                valid = True
            except UnicodeDecodeError:
                valid = False
            cuts = sorted(random.Random(s + 1).sample(range(len(data) + 1), min(3, len(data) + 1)))
            cases.append(Case("random/utf8-%d-%s" % (k, "valid" if valid else "invalid"),
                              utf8_case(data, cuts, valid), "close 1000" if valid else "error -34"))
    return cases


def random_text(rng):
    parts = []
    for _ in range(rng.randint(0, 12)):
        r = rng.random()
        if r < 0.5:
            cp = rng.choice([rng.randrange(0x20, 0x7F), rng.randrange(0x80, 0x800), rng.randrange(0x800, 0xD800),
                             rng.randrange(0xE000, 0x10000), rng.randrange(0x10000, 0x110000)])
            parts.append(chr(cp).encode("utf-8"))
        elif r < 0.8:
            parts.append(bytes([rng.randrange(256) for _ in range(rng.randint(1, 3))]))
        else:
            parts.append(rng.choice([b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xc0\x80", b"\xe0\x80\x80", b"\xef\xbf\xbf", b"\xf0\x90\x80"]))
    return b"".join(parts)


def utf8_case(data, cuts, valid):
    def run(port):
        c = handshake(port)
        points = [0] + [x for x in cuts if 0 < x < len(data)] + [len(data)]
        pieces = [data[points[i]:points[i + 1]] for i in range(len(points) - 1)] or [b""]
        wire = b"".join(frame(1 if i == 0 else 0, piece, i == len(pieces) - 1, os.urandom(4))
                        for i, piece in enumerate(pieces))
        try:
            c.send(wire)
        except (BrokenPipeError, ConnectionResetError):
            # The server may fail the connection at an early fragment and close
            # before the rest arrives; its close frame is still in our buffer.
            assert not valid
        if valid:
            op, got, _ = c.read_message()
            assert op == 1 and got == data
            c.send_frame(8, struct.pack(">H", 1000))
            op, got, _ = c.read_message()
            assert op == 8
            assert c.at_eof()
        else:
            expect_close(c, 1007)
    return run


def main():
    binary = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    nrandom = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    mode = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    global ECHO_PIECES, TLS
    ECHO_PIECES = mode == 1
    extra = []
    if len(sys.argv) > 5:
        import ssl
        pki = sys.argv[5]
        TLS = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        TLS.load_verify_locations(os.path.join(pki, "ca.pem"))
        TLS.set_alpn_protocols(["http/1.1"])
        extra = [os.path.join(pki, "server.pem"), os.path.join(pki, "server.key")]
    if mode == 3:
        cases = timeout_cases()
    else:
        cases = build_cases(mode) + random_cases(seed, nrandom)
    started = time.time()
    proc = subprocess.Popen([binary, str(len(cases)), "0", str(mode)] + extra, stdout=subprocess.PIPE, text=True)
    first = proc.stdout.readline().strip()
    assert first.startswith("port "), first
    port = int(first.split()[1])
    failures = []
    for i, case in enumerate(cases):
        try:
            case.run(port)
            outcome = None
        except Exception as e:  # recorded
            outcome = repr(e)
        line = proc.stdout.readline().strip()
        want = "conn %d %s" % (i, case.expect_line)
        if outcome is None and not line.startswith(want):
            outcome = "server line %r, expected %r" % (line, want)
        if outcome is None and (" error " in line or " io " in line) and not line.endswith(" len 0"):
            outcome = "server line %r: an error must report len 0" % line
        if outcome is not None:
            failures.append((case.name, outcome))
    tail = proc.stdout.read()
    proc.wait(timeout=30)
    for name, why in failures:
        print("FAIL", name, why)
    print("server mode %d%s seed %d: %d cases, %d failures, server exit %d (%s), %.1f s" % (
        mode, " wss" if TLS is not None else "", seed, len(cases), len(failures), proc.returncode,
        tail.strip(), time.time() - started))
    sys.exit(1 if failures or proc.returncode != 0 else 0)


if __name__ == "__main__":
    main()
