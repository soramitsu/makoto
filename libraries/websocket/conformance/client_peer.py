#!/opt/homebrew/bin/python3.12
"""Conformance of the Makoto WebSocket client against an independent Python server.

usage: client_peer.py PATH_TO_CLIENT_BINARY [SEED] [RANDOM_CASES]

Listens on 127.0.0.1, starts the client for one connection per case and plays the
server: checks the client's request (tungstenite 0.26.2 layout: request line, then
Host, Connection, Upgrade, Sec-WebSocket-Version, Sec-WebSocket-Key; a 16-byte
random key), answers with a good or a broken 101 (each broken one must be refused
with the tungstenite error the client owes), then exchanges frames: every client
frame must be masked with a fresh key, echoes must match, pings must be answered,
closes echoed, the client's own closing handshake must complete, and malformed
server frames must be failed with the right close code.
"""
import base64
import os
import random
import socket
import struct
import subprocess
import sys
import threading
import time

import wsref
from wsref import frame, Conn


def response(key, status=b"HTTP/1.1 101 Switching Protocols", fields=None, accept=None):
    acc = accept if accept is not None else wsref.accept_for(key)
    if fields is None:
        fields = [(b"Upgrade", b"websocket"), (b"Connection", b"Upgrade"), (b"Sec-WebSocket-Accept", acc)]
    out = status + b"\r\n"
    for n, v in fields:
        out += n + b": " + v + b"\r\n"
    return out + b"\r\n"


def check_request(raw, port):
    head, _, rest = raw.partition(b"\r\n\r\n")
    lines = head.split(b"\r\n")
    assert lines[0] == b"GET /events HTTP/1.1", lines[0]
    names = [l.split(b":", 1)[0] for l in lines[1:]]
    assert names == [b"Host", b"Connection", b"Upgrade", b"Sec-WebSocket-Version", b"Sec-WebSocket-Key"], names
    d = {l.split(b":", 1)[0].lower(): l.split(b":", 1)[1].strip() for l in lines[1:]}
    assert d[b"host"] == b"127.0.0.1:%d" % port, d[b"host"]
    assert d[b"connection"] == b"Upgrade" and d[b"upgrade"] == b"websocket", d
    assert d[b"sec-websocket-version"] == b"13", d
    key = d[b"sec-websocket-key"]
    assert len(key) == 24 and len(base64.b64decode(key, validate=True)) == 16, key
    assert rest == b"", rest
    return key


class Case:
    def __init__(self, name, run, expect_line):
        self.name = name
        self.run = run  # run(sock, port, keys) with the accepted socket
        self.expect_line = expect_line


def accept_ws(sock, port, keys):
    raw = wsref.read_head(sock)
    key = check_request(raw, port)
    assert key not in keys, "the client reused a handshake key"
    keys.add(key)
    return key


def opened(sock, port, keys):
    key = accept_ws(sock, port, keys)
    sock.sendall(response(key))
    return Conn(sock, client=False)


def read_client_frame(c, masks):
    f = c.read_frame()
    fin, rsv, op, masked, mask, payload = f
    assert masked, "client frame not masked"
    assert rsv == 0, "client set RSV bits"
    masks.append(mask)
    return f


def expect_close_from_client(c, code, masks):
    fin, rsv, op, masked, mask, payload = read_client_frame(c, masks)
    assert op == 8, ("expected close", op, payload)
    got = struct.unpack(">H", payload[:2])[0] if len(payload) >= 2 else None
    assert got == code, ("close code", got, code)
    return payload


def handshake_refused(fields_fn, status=b"HTTP/1.1 101 Switching Protocols"):
    def run(sock, port, keys):
        key = accept_ws(sock, port, keys)
        sock.sendall(response(key, status=status, fields=fields_fn(key)))
        sock.settimeout(10)
        assert sock.recv(1024) == b"", "client sent data after a refused handshake"
    return run


def good_fields(key):
    return [(b"Upgrade", b"websocket"), (b"Connection", b"Upgrade"), (b"Sec-WebSocket-Accept", wsref.accept_for(key))]


def echo_session(messages, server_closes=True, fragment=1, chunk=None):
    def run(sock, port, keys):
        c = opened(sock, port, keys)
        masks = []
        for op, data in messages:
            if fragment > 1 and len(data) > 1:
                step = -(-len(data) // fragment)
                wire = b""
                for i, at in enumerate(range(0, len(data), step)):
                    piece = data[at:at + step]
                    wire += frame(op if i == 0 else 0, piece, at + step >= len(data))
            else:
                wire = frame(op, data)
            if chunk:
                for i in range(0, len(wire), chunk):
                    c.send(wire[i:i + chunk])
            else:
                c.send(wire)
            frames = []
            while True:
                f = read_client_frame(c, masks)
                frames.append(f)
                if f[0]:
                    break
            assert frames[0][2] == op and b"".join(f[5] for f in frames) == data, ("echo", op, len(data))
        if server_closes:
            c.send_frame(8, struct.pack(">H", 1000) + b"srv")
            payload = expect_close_from_client(c, 1000, masks)
            assert payload == struct.pack(">H", 1000) + b"srv", payload
            assert c.at_eof()
        assert len(set(masks)) == len(masks) or len(masks) < 3, "masking keys repeat"
    return run


def build_cases():
    cases = []
    add = lambda name, run, line: cases.append(Case(name, run, line))
    add("handshake/good", echo_session([(1, b"hello")]), "close 1000 5")
    add("handshake/status-200", handshake_refused(good_fields, b"HTTP/1.1 200 OK"), "handshake -12")
    add("handshake/http-1.0", handshake_refused(good_fields, b"HTTP/1.0 101 Switching Protocols"), "handshake -11")
    add("handshake/bad-accept", handshake_refused(
        lambda k: [(b"Upgrade", b"websocket"), (b"Connection", b"Upgrade"), (b"Sec-WebSocket-Accept", wsref.accept_for(k + b"x"))]),
        "handshake -15")
    add("handshake/no-accept", handshake_refused(lambda k: [(b"Upgrade", b"websocket"), (b"Connection", b"Upgrade")]), "handshake -15")
    add("handshake/no-upgrade", handshake_refused(lambda k: [(b"Connection", b"Upgrade"), (b"Sec-WebSocket-Accept", wsref.accept_for(k))]), "handshake -13")
    add("handshake/upgrade-h2c", handshake_refused(lambda k: [(b"Upgrade", b"h2c"), (b"Connection", b"Upgrade"), (b"Sec-WebSocket-Accept", wsref.accept_for(k))]), "handshake -13")
    add("handshake/no-connection", handshake_refused(lambda k: [(b"Upgrade", b"websocket"), (b"Sec-WebSocket-Accept", wsref.accept_for(k))]), "handshake -14")
    # tungstenite compares the first Connection value with "Upgrade" exactly (no token list).
    add("handshake/connection-list", handshake_refused(lambda k: [(b"Upgrade", b"websocket"), (b"Connection", b"keep-alive, Upgrade"), (b"Sec-WebSocket-Accept", wsref.accept_for(k))]), "handshake -14")
    add("handshake/extensions", handshake_refused(lambda k: good_fields(k) + [(b"Sec-WebSocket-Extensions", b"permessage-deflate")]), "handshake -16")
    add("handshake/protocol", handshake_refused(lambda k: good_fields(k) + [(b"Sec-WebSocket-Protocol", b"chat")]), "handshake -17")

    def case_insensitive(sock, port, keys):
        key = accept_ws(sock, port, keys)
        sock.sendall(response(key, fields=[(b"upgrade", b"WebSocket"), (b"connection", b"upgrade"), (b"sec-websocket-accept", wsref.accept_for(key))]))
        c = Conn(sock, client=False)
        c.send_frame(8, b"")
        masks = []
        payload = expect_close_from_client(c, None, masks)
        assert payload == b""
        assert c.at_eof()
    add("handshake/names-and-values-any-case", case_insensitive, "close 0 0")

    def frame_with_101(sock, port, keys):
        key = accept_ws(sock, port, keys)
        sock.sendall(response(key) + frame(2, b"\x00\x01early"))
        c = Conn(sock, client=False)
        masks = []
        f = read_client_frame(c, masks)
        assert f[2] == 2 and f[5] == b"\x00\x01early"
        c.send_frame(8, struct.pack(">H", 1001))
        expect_close_from_client(c, 1001, masks)
        assert c.at_eof()
    add("handshake/frame-in-same-packet", frame_with_101, "close 1001 2")

    rng = random.Random(5)
    add("frames/boundaries", echo_session([(2, rng.randbytes(n)) for n in [0, 1, 125, 126, 127, 65535, 65536, 70000]]), "close 1000 5")
    add("frames/fragmented-text", echo_session([(1, ("κόσμε €𐍈 " * 300).encode())], fragment=9), "close 1000 5")
    add("frames/byte-by-byte", echo_session([(1, b"abc"), (2, b"\xff" * 300)], chunk=1), "close 1000 5")
    add("frames/1MiB", echo_session([(2, rng.randbytes(1048576))], fragment=4), "close 1000 5")

    def ping(sock, port, keys):
        c = opened(sock, port, keys)
        masks = []
        c.send_frame(9, b"kyc-status")
        f = read_client_frame(c, masks)
        assert f[2] == 10 and f[5] == b"kyc-status", f
        c.send_frame(1, b"Hel", fin=False)
        c.send_frame(9, b"")
        c.send_frame(0, b"lo")
        f = read_client_frame(c, masks)
        assert f[2] == 10 and f[5] == b""
        f = read_client_frame(c, masks)
        assert f[2] == 1 and f[5] == b"Hello"
        c.send_frame(8, struct.pack(">H", 3001))
        expect_close_from_client(c, 3001, masks)
        assert c.at_eof()
    add("frames/ping-pong", ping, "close 3001 2")

    def client_closes(sock, port, keys):
        c = opened(sock, port, keys)
        masks = []
        c.send_frame(1, b"please close")
        payload = expect_close_from_client(c, 1000, masks)
        assert payload == struct.pack(">H", 1000) + b"bye", payload
        # Frames after the client's close are discarded until our close arrives.
        c.send_frame(1, b"ignored")
        c.send_frame(8, struct.pack(">H", 1000))
        assert c.at_eof(), "client did not close the TCP stream"
    add("close/client-initiated", client_closes, "closed 8 code 1000")

    def client_closes_peer_vanishes(sock, port, keys):
        c = opened(sock, port, keys)
        masks = []
        c.send_frame(1, b"please close")
        expect_close_from_client(c, 1000, masks)
        sock.shutdown(socket.SHUT_WR)
        c.at_eof()
    add("close/client-initiated-peer-eof", client_closes_peer_vanishes, "closed -61 code 0")

    def server_vanishes_after_101(sock, port, keys):
        opened(sock, port, keys)
        sock.shutdown(socket.SHUT_WR)
        c = Conn(sock, client=False)
        assert c.at_eof(), "client did not close after end of stream"
    # The transport ends before any frame: the error reports len 0 (the bytes a
    # frame header still needs must not leak into the answer's len).
    add("transport/eof-right-after-101", server_vanishes_after_101, "io -61 msgs 0 len 0")

    def server_vanishes_mid_header(sock, port, keys):
        c = opened(sock, port, keys)
        c.send(frame(2, b"x" * 300)[:3])
        sock.shutdown(socket.SHUT_WR)
        assert c.at_eof()
    add("transport/eof-inside-extended-length", server_vanishes_mid_header, "io -61 msgs 0 len 0")

    corpus = [
        ("masked-server-frame", frame(1, b"x", True, os.urandom(4)), 1002, "error -4"),
        ("rsv1", frame(1, b"x", rsv=4), 1002, "error -1"),
        ("opcode-3", frame(3, b""), 1002, "error -2"),
        ("opcode-11", frame(11, b""), 1002, "error -2"),
        ("ping-126", frame(9, b"p" * 126), 1002, "error -6"),
        ("pong-not-fin", frame(10, b"p", False), 1002, "error -5"),
        ("close-1-byte", frame(8, b"\x03"), 1002, "error -20"),
        ("close-1005", frame(8, struct.pack(">H", 1005)), 1002, "error -21"),
        ("close-bad-utf8", frame(8, struct.pack(">H", 1000) + b"\xc3"), 1007, "error -22"),
        ("text-bad-utf8", frame(1, b"\xed\xbf\xbf"), 1007, "error -34"),
        ("utf8-across-fragments", frame(1, b"\xf0\x9f", False) + frame(0, b"\x90"), 1007, "error -34"),
        ("continuation-first", frame(0, b"x"), 1002, "error -31"),
        ("data-inside-fragmented", frame(2, b"x", False) + frame(1, b"y"), 1002, "error -32"),
        ("length-not-minimal", frame(2, b"abc", length_form=16), 1002, "error -7"),
        ("frame-over-limit", frame(2, b"q" * 1048577)[:20], 1009, "error -9"),
        ("message-over-limit", frame(2, b"q" * 600000, False) + frame(0, b"q" * 600000), 1009, "error -33"),
    ]
    for name, wire, code, line in corpus:
        def run(sock, port, keys, wire=wire, code=code):
            c = opened(sock, port, keys)
            masks = []
            try:
                c.send(wire)
            except (BrokenPipeError, ConnectionResetError):
                pass
            expect_close_from_client(c, code, masks)
            assert c.at_eof(allow_reset=True)
        add("malformed/" + name, run, line)
    return cases


def random_cases(seed, count):
    out = []
    rng = random.Random(seed)
    for k in range(count):
        msgs = []
        for _ in range(rng.randint(1, 5)):
            n = rng.choice([0, 1, 125, 126, 65535, 65536, rng.randrange(0, 300000)])
            if rng.random() < 0.5:
                msgs.append((2, rng.randbytes(n)))
            else:
                msgs.append((1, "".join(chr(rng.choice([rng.randrange(0x20, 0x7F), rng.randrange(0xA0, 0xD800), rng.randrange(0x10000, 0x110000)])) for _ in range(min(n, 20000))).encode()))
        frag = rng.choice([1, 1, 2, 5, 33])
        chunk = rng.choice([None, None, 7, 1000])
        out.append(Case("random/echo-%d" % k, echo_session(msgs, fragment=frag, chunk=chunk), "close 1000 5"))
    return out


def main():
    binary = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    nrandom = int(sys.argv[3]) if len(sys.argv) > 3 else 100
    cases = build_cases() + random_cases(seed, nrandom)
    lst = socket.socket()
    lst.bind(("127.0.0.1", 0))
    lst.listen(16)
    port = lst.getsockname()[1]
    started = time.time()
    proc = subprocess.Popen([binary, str(port), str(len(cases))], stdout=subprocess.PIPE, text=True)
    keys = set()
    failures = []
    lst.settimeout(30)
    for i, case in enumerate(cases):
        outcome = None
        try:
            sock, _ = lst.accept()
            sock.settimeout(10)
            try:
                case.run(sock, port, keys)
            finally:
                sock.close()
        except Exception as e:  # recorded
            outcome = repr(e)
        line = proc.stdout.readline().strip()
        want = "conn %d %s" % (i, case.expect_line)
        if outcome is None and not line.startswith(want):
            outcome = "client line %r, expected %r" % (line, want)
        if outcome is None and (" error " in line or " io " in line) and not line.endswith(" len 0"):
            outcome = "client line %r: an error must report len 0" % line
        if outcome is not None:
            failures.append((case.name, outcome))
    tail = proc.stdout.read()
    proc.wait(timeout=30)
    for name, why in failures:
        print("FAIL", name, why)
    print("client seed %d: %d cases, %d failures, %d distinct handshake keys, client exit %d (%s), %.1f s" % (
        seed, len(cases), len(failures), len(keys), proc.returncode, tail.strip(), time.time() - started))
    sys.exit(1 if failures or proc.returncode != 0 else 0)


if __name__ == "__main__":
    main()
