"""Scenario and randomized-session tests of the h2 client engine (src/conn.mkt).

Usage:
  K=/path/to/kamotsu
  $K --package conformance/harness build
  python3.12 -B conformance/engine.py [--seed N] [--sessions N] [--bin PATH]

Python plays the server: it builds frames with h2ref, feeds them to the engine in the
conformance harness, and predicts the events the engine must report. Every octet the
engine writes goes through ClientChecker, an independent model of what a client may send
(RFC 9113): preface and SETTINGS first, odd increasing stream identifiers, contiguous
header blocks that decode to the request fields, DATA only on open streams and within
both send windows, frames within the peer's maximum frame size, WINDOW_UPDATEs that keep
receive windows at or below 2^31-1, acknowledgements for every SETTINGS and PING.
Exit status 1 on any disagreement.
"""

import argparse
import os
import random
import select
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import h2ref  # noqa: E402

DEFAULT_BIN = HERE / "harness" / "target" / "debug" / "h2_conformance"

NEED_MORE, NONE, HEADERS, TRAILERS, DATA, RESET, GOAWAY, SETTINGS, WINDOW, PONG, \
    STREAM_ERROR, CONN_ERROR, CLOSED, FLUSH = range(14)
EV_NAMES = ["NEED_MORE", "NONE", "HEADERS", "TRAILERS", "DATA", "RESET", "GOAWAY", "SETTINGS",
            "WINDOW", "PONG", "STREAM_ERROR", "CONN_ERROR", "CLOSED", "FLUSH"]
SENT, SEND_CLOSED, SEND_BLOCKED, SEND_INVALID, SEND_LIMIT = range(5)
PREFACE = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
F = h2ref.frame
MAX_WINDOW = (1 << 31) - 1

# Frame types and flags
T_DATA, T_HEADERS, T_PRIORITY, T_RST, T_SETTINGS, T_PUSH, T_PING, T_GOAWAY, T_WINDOW, T_CONT = range(10)
END_STREAM, ACK, END_HEADERS, PADDED, PRIORITY_FLAG = 1, 1, 4, 8, 32


def field_list(fields):
    out = bytearray()
    for n, v in fields:
        out += struct.pack(">HH", len(n), len(v)) + n + v
    return bytes(out)


def parse_fields(tokens):
    out = []
    for tok in tokens:
        if tok == "?":
            out.append((b"?", b"?"))
            continue
        n, v = tok.split("=")
        out.append((bytes.fromhex(n), bytes.fromhex(v)))
    return out


class Event:
    def __init__(self, kind, stream, code, es, consumed, data=None, fields=None):
        self.kind, self.stream, self.code, self.es, self.consumed = kind, stream, code, es, consumed
        self.data, self.fields = data, fields

    def key(self):
        return (self.kind, self.stream, self.code, self.es, self.data, self.fields)

    def __repr__(self):
        extra = ""
        if self.data is not None:
            extra = " data=%s" % (self.data[:24].hex() + ("..." if len(self.data) > 24 else ""))
        if self.fields is not None:
            extra = " fields=%r" % (self.fields[:4],)
        return "<%s s=%d code=%d es=%d%s>" % (EV_NAMES[self.kind], self.stream, self.code,
                                             self.es, extra)


def parse_step(line):
    if not line.startswith("S"):
        raise AssertionError("bad step line %r" % line[:200])
    items = line[1:].split(" ;")
    tail = items[-1].split()
    if tail[0] != "left":
        raise AssertionError("bad step line %r" % line[:200])
    events = []
    for it in items[:-1]:
        toks = it.split()
        kind, stream, code, es, consumed = map(int, toks[:5])
        rest = toks[5:]
        data = fields = None
        if kind in (DATA, GOAWAY):
            data = bytes.fromhex(rest[0][2:]) if rest else b""
        elif kind in (HEADERS, TRAILERS):
            fields = parse_fields(rest)
        events.append(Event(kind, stream, code, es, consumed, data, fields))
    return events, int(tail[1])


class Harness:
    """The conformance harness run interactively: one command in, one line out."""

    def __init__(self, binary, timeout=120):
        self.p = subprocess.Popen([str(binary)], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.fd = self.p.stdout.fileno()
        self.buf = b""
        self.timeout = timeout

    def cmd(self, op, payload=b""):
        self.p.stdin.write(op.encode() + struct.pack(">I", len(payload)) + payload)
        self.p.stdin.flush()
        while b"\n" not in self.buf:
            ready, _, _ = select.select([self.fd], [], [], self.timeout)
            if not ready:
                self.p.kill()
                raise RuntimeError("harness gave no answer to %r within %ds" % (op, self.timeout))
            chunk = os.read(self.fd, 1 << 20)
            if not chunk:
                raise RuntimeError("harness exited with %r" % self.p.wait())
            self.buf += chunk
        line, _, self.buf = self.buf.partition(b"\n")
        return line.decode()

    def close(self):
        self.p.stdin.close()
        self.p.wait(timeout=30)


def settings_payload(pairs):
    return b"".join(struct.pack(">HI", k, v) for k, v in pairs)


class ClientChecker:
    """What the client may write, from the server's side of the connection."""

    def __init__(self):
        self.buf = b""
        self.preface = False
        self.settings = False
        self.errors = []
        self.dec = h2ref.Decoder(4096, 1 << 30)
        self.peer_max_frame = 16384
        self.server_initial = 65535      # the server's SETTINGS_INITIAL_WINDOW_SIZE
        self.conn_send = 65535           # client -> server, connection
        self.client_initial = 65535      # the client's SETTINGS_INITIAL_WINDOW_SIZE
        self.conn_recv = 65535           # server -> client, connection, as the server sees it
        self.streams = {}                # id -> state
        self.last_id = 0
        self.block = None                # (stream, flags, fragments)
        self.pings = []                  # server PING payloads not yet acknowledged
        self.unacked = 0                 # server SETTINGS not yet acknowledged
        self.client_pings = []
        self.expect = {}                 # stream -> (fields, end_stream)
        self.resets = []
        self.goaways = []
        self.frames = []

    def fail(self, msg):
        if len(self.errors) < 20:
            self.errors.append(msg)

    # Server -> client, applied once the engine has consumed the frame.
    def server_frame(self, kind, flags, stream, payload):
        if kind == T_SETTINGS and not flags & ACK:
            self.unacked += 1
            for i in range(0, len(payload) - len(payload) % 6, 6):
                k, v = struct.unpack(">HI", payload[i:i + 6])
                if k == 4:
                    for s in self.streams.values():
                        s["send"] += v - self.server_initial
                    self.server_initial = v
                elif k == 5:
                    self.peer_max_frame = v
        elif kind == T_WINDOW and len(payload) == 4:
            inc = int.from_bytes(payload, "big") & MAX_WINDOW
            if stream == 0:
                self.conn_send += inc
            elif stream in self.streams:
                self.streams[stream]["send"] += inc
        elif kind == T_PING and not flags & ACK:
            self.pings.append(payload)
        elif kind == T_PING and flags & ACK:
            if payload in self.client_pings:
                self.client_pings.remove(payload)
        elif kind == T_DATA:
            self.conn_recv -= len(payload)
            s = self.streams.get(stream)
            if s is not None:
                s["recv"] -= len(payload)
                if flags & END_STREAM:
                    s["remote_closed"] = True
        elif kind == T_HEADERS and flags & END_STREAM and stream in self.streams:
            self.streams[stream]["remote_closed"] = True
        elif kind == T_RST and stream in self.streams:
            self.streams[stream]["reset"] = True

    def client_bytes(self, data):
        self.buf += data
        if not self.preface:
            if len(self.buf) < 24:
                return
            if self.buf[:24] != PREFACE:
                self.fail("no connection preface: %s" % self.buf[:24].hex())
            self.preface = True
            self.buf = self.buf[24:]
        frames, self.buf = h2ref.read_frames(self.buf)
        for n, kind, flags, stream, payload in frames:
            self.client_frame(n, kind, flags, stream, payload)

    def client_frame(self, n, kind, flags, stream, payload):
        self.frames.append((kind, flags, stream, len(payload)))
        if n > self.peer_max_frame:
            self.fail("frame of %d octets above the peer maximum %d" % (n, self.peer_max_frame))
        if not self.settings:
            if kind != T_SETTINGS or flags & ACK:
                self.fail("first frame is not SETTINGS: %d" % kind)
            self.settings = True
            if n % 6:
                self.fail("SETTINGS length %d" % n)
            for i in range(0, n - n % 6, 6):
                k, v = struct.unpack(">HI", payload[i:i + 6])
                if k == 2 and v != 0:
                    self.fail("push not disabled")
                if k == 4:
                    if v > MAX_WINDOW:
                        self.fail("initial window too large")
                    self.client_initial = v
            return
        if self.block is not None and (kind != T_CONT or stream != self.block[0]):
            self.fail("frame %d inside a header block" % kind)
            self.block = None
        if kind == T_HEADERS:
            if stream % 2 != 1 or stream <= self.last_id:
                self.fail("stream %d after %d" % (stream, self.last_id))
            self.last_id = max(self.last_id, stream)
            self.streams[stream] = dict(send=self.server_initial, recv=self.client_initial,
                                        local_closed=False, remote_closed=False, reset=False)
            body = payload
            if flags & PADDED or flags & PRIORITY_FLAG:
                self.fail("client used padding or priority")
            self.block = (stream, flags, [body])
            if flags & END_HEADERS:
                self.finish_block()
        elif kind == T_CONT:
            if self.block is None:
                self.fail("CONTINUATION outside a header block")
                return
            self.block[2].append(payload)
            if flags & END_HEADERS:
                self.finish_block()
        elif kind == T_DATA:
            s = self.streams.get(stream)
            if s is None or s["local_closed"] or s["reset"]:
                self.fail("DATA on stream %d that is not open" % stream)
                return
            self.conn_send -= n
            s["send"] -= n
            if self.conn_send < 0:
                self.fail("connection send window below zero: %d" % self.conn_send)
            if s["send"] < 0:
                self.fail("stream %d send window below zero: %d" % (stream, s["send"]))
            if flags & END_STREAM:
                s["local_closed"] = True
        elif kind == T_SETTINGS:
            if not flags & ACK:
                self.fail("second SETTINGS from client")
            elif n:
                self.fail("SETTINGS ACK with payload")
            else:
                self.unacked -= 1
                if self.unacked < 0:
                    self.fail("SETTINGS ACK without SETTINGS")
        elif kind == T_PING:
            if n != 8 or stream:
                self.fail("bad PING")
            elif flags & ACK:
                if payload in self.pings:
                    self.pings.remove(payload)
                else:
                    self.fail("PING ACK for a ping never sent: %s" % payload.hex())
            else:
                self.client_pings.append(payload)
        elif kind == T_WINDOW:
            inc = int.from_bytes(payload, "big") & MAX_WINDOW if n == 4 else -1
            if inc < 1:
                self.fail("WINDOW_UPDATE increment %d" % inc)
            if stream == 0:
                self.conn_recv += inc
                if self.conn_recv > MAX_WINDOW:
                    self.fail("connection receive window above 2^31-1")
            else:
                s = self.streams.get(stream)
                if s is None:
                    self.fail("WINDOW_UPDATE for unknown stream %d" % stream)
                else:
                    s["recv"] += inc
                    if s["recv"] > MAX_WINDOW:
                        self.fail("stream receive window above 2^31-1")
        elif kind == T_RST:
            if n != 4 or stream == 0 or stream not in self.streams:
                self.fail("bad RST_STREAM on %d" % stream)
            else:
                self.resets.append((stream, int.from_bytes(payload, "big")))
                self.streams[stream]["reset"] = True
        elif kind == T_GOAWAY:
            if stream != 0 or n < 8:
                self.fail("bad GOAWAY")
            else:
                self.goaways.append(int.from_bytes(payload[4:8], "big"))
        else:
            self.fail("client sent frame type %d" % kind)

    def finish_block(self):
        stream, flags, frags = self.block
        self.block = None
        try:
            fields = self.dec.decode(b"".join(frags))
        except h2ref.HpackError as e:
            self.fail("request block on %d does not decode: %s" % (stream, e))
            return
        want = self.expect.pop(stream, None)
        if want is None:
            self.fail("unexpected header block on %d" % stream)
        elif fields != want[0] or bool(flags & END_STREAM) != want[1]:
            self.fail("stream %d fields %r != %r" % (stream, fields[:3], want[0][:3]))
        if flags & END_STREAM:
            self.streams[stream]["local_closed"] = True


class Client:
    def __init__(self, h, sw=65535, cw=65535, ml=16384):
        self.h = h
        self.h.cmd("N", struct.pack(">III", sw, cw, ml))
        self.chk = ClientChecker()
        self.pending = b""   # server octets fed but not yet consumed by the engine

    def flush(self, room=65535):
        parts = self.h.cmd("W", struct.pack(">I", room)).split()
        out = bytes.fromhex(parts[2]) if len(parts) > 2 else b""
        assert int(parts[1]) == len(out)
        self.chk.client_bytes(out)
        return out

    def request(self, fields, end_stream=False, room=65535, raw=None):
        lst = field_list(fields) if raw is None else raw
        line = self.h.cmd("R", bytes([1 if end_stream else 0]) + struct.pack(">I", room) + lst)
        code, stream, written, sent, out = self.sent(line)
        if code == SENT:
            self.chk.expect[stream] = (fields, end_stream)
            self.chk.client_bytes(out)
        return code, stream, out

    def data(self, stream, data, end_stream=False, room=65535):
        if len(data) > 60000:
            # A command carries at most 65535 octets; one frame never takes more anyway.
            data, end_stream = data[:60000], False
        line = self.h.cmd("A", struct.pack(">IBI", stream, 1 if end_stream else 0, room) + data)
        code, s, written, sent, out = self.sent(line)
        self.chk.client_bytes(out)
        return code, sent, out

    @staticmethod
    def sent(line):
        parts = line.split()
        out = bytes.fromhex(parts[5]) if len(parts) > 5 else b""
        code, stream, written, sent = map(int, parts[1:5])
        assert written == len(out), line[:200]
        return code, stream, written, sent, out

    def reset(self, stream, code):
        return self.h.cmd("X", struct.pack(">II", stream, code)) == "X 1"

    def goaway(self, code):
        self.h.cmd("G", struct.pack(">I", code))

    def ping(self, payload):
        return self.h.cmd("P", payload) == "P 1"

    def capacity(self, stream):
        parts = self.h.cmd("C", struct.pack(">I", stream)).split()
        return parts[1] == "1", int(parts[2])

    def step(self, data, auto_flush=True):
        """Feeds server octets (in commands of at most 40000 octets); with `auto_flush`,
        flushes and continues on EV_FLUSH and leaves those events out."""
        events = []
        left = 0
        pos = 0
        while True:
            chunk = data[pos:pos + 40000]
            pos += len(chunk)
            self.pending += chunk
            more, left = parse_step(self.h.cmd("S", chunk))
            self.consume(more)
            events += more
            while auto_flush and events and events[-1].kind == FLUSH:
                self.flush()
                more, left = parse_step(self.h.cmd("S", b""))
                self.consume(more)
                events += more
            if pos >= len(data) or (events and events[-1].kind in (CONN_ERROR, CLOSED, FLUSH)):
                break
        if auto_flush:
            events = [e for e in events if e.kind != FLUSH]
        return events, left

    def consume(self, events):
        for e in events:
            if e.consumed:
                frame = self.pending[:e.consumed]
                self.pending = self.pending[e.consumed:]
                n = int.from_bytes(frame[:3], "big")
                self.chk.server_frame(frame[3], frame[4],
                                      int.from_bytes(frame[5:9], "big") & MAX_WINDOW,
                                      frame[9:9 + n])


class Report:
    def __init__(self):
        self.counts = {}
        self.failures = []

    def check(self, cat, cond, msg=""):
        self.counts.setdefault(cat, [0, 0])[0 if cond else 1] += 1
        if not cond and len(self.failures) < 40:
            self.failures.append("%s: %s" % (cat, msg))
        return cond


def chooser(rng):
    def choose(has_full):
        if has_full is None:
            return rng.random() < 0.5
        kinds = ["incremental", "without", "never"]
        if has_full:
            kinds += ["indexed", "indexed"]
        return rng.choice(kinds)
    return choose


def plain(has_full):
    if has_full is None:
        return False
    return "indexed" if has_full else "without"


class Server:
    def __init__(self, rng=None):
        self.rng = rng
        self.enc = h2ref.Encoder(4096, rng)

    def block(self, fields):
        return self.enc.encode(fields, chooser(self.rng) if self.rng else plain)


REQ = [(b":method", b"POST"), (b":scheme", b"https"), (b":path", b"/niue.v1.Ledger/Submit"),
       (b":authority", b"kasumi.local:50051"), (b"content-type", b"application/grpc"),
       (b"te", b"trailers"), (b"grpc-timeout", b"5S")]
RESP = [(b":status", b"200"), (b"content-type", b"application/grpc")]
TRAIL = [(b"grpc-status", b"0"), (b"grpc-message", b"")]


def kinds(events):
    return [(e.kind, e.stream, e.code) for e in events]


def handshake(c, rep, cat, server_settings=(), sw=65535, ml=16384):
    out = c.flush()
    want = PREFACE + F(T_SETTINGS, 0, 0, settings_payload([(2, 0), (4, sw), (6, ml)]))
    rep.check(cat, out[:len(want)] == want, "preface %s" % out[:80].hex())
    events, left = c.step(F(T_SETTINGS, 0, 0, settings_payload(server_settings)))
    rep.check(cat, kinds(events) == [(SETTINGS, 0, 0)] and left == 0, repr(events))
    out = c.flush()
    rep.check(cat, F(T_SETTINGS, ACK, 0, b"") in out, "no SETTINGS ACK: %s" % out.hex())


def expect_conn_error(c, rep, cat, data, code, prefix=()):
    events, left = c.step(data)
    ok = events and events[-1].kind == CONN_ERROR and events[-1].code == code
    rep.check(cat, ok, "want conn error %d got %r" % (code, events[-3:]))
    out = c.flush()
    frames, _ = h2ref.read_frames(out)
    gw = [p for (n, k, fl, s, p) in frames if k == T_GOAWAY]
    rep.check(cat, gw and int.from_bytes(gw[-1][4:8], "big") == code, "GOAWAY %s" % out.hex())
    more, _ = c.step(F(T_PING, 0, 0, b"12345678"))
    rep.check(cat, kinds(more) == [(CLOSED, 0, 0)], "after error %r" % more)


def fresh(h, rep, cat, sw=65535, cw=65535, ml=16384, server_settings=()):
    c = Client(h, sw, cw, ml)
    handshake(c, rep, cat, server_settings, sw=max(65535, min(sw, MAX_WINDOW)), ml=min(ml, 16384))
    return c


def open_stream(c, rep, cat, end_stream=False, fields=REQ):
    code, stream, out = c.request(fields, end_stream)
    rep.check(cat, code == SENT, "request refused %d" % code)
    return stream


def response(srv, stream, fields=RESP, end_stream=False):
    return F(T_HEADERS, END_HEADERS | (END_STREAM if end_stream else 0), stream, srv.block(fields))


# ---------------------------------------------------------------------------------------
# Scenarios

def scenario_exchange(h, rep):
    cat = "engine-exchange"
    c = fresh(h, rep, cat)
    srv = Server()
    s1 = open_stream(c, rep, cat)
    s3 = open_stream(c, rep, cat)
    rep.check(cat, (s1, s3) == (1, 3), "ids %d %d" % (s1, s3))
    code, sent, out = c.data(s1, b"\x00\x00\x00\x00\x05hello", end_stream=True)
    rep.check(cat, code == SENT and sent == 10, "data %d %d" % (code, sent))
    code, sent, out = c.data(s1, b"more")
    rep.check(cat, code == SEND_INVALID, "data after end %d" % code)
    events, _ = c.step(response(srv, s1))
    rep.check(cat, [(e.kind, e.stream, e.fields) for e in events] == [(HEADERS, 1, RESP)], repr(events))
    events, _ = c.step(F(T_DATA, 0, s1, b"\x00\x00\x00\x00\x02ok"))
    rep.check(cat, [(e.kind, e.data, e.es) for e in events] == [(DATA, b"\x00\x00\x00\x00\x02ok", 0)],
              repr(events))
    events, _ = c.step(response(srv, s1, TRAIL, end_stream=True))
    rep.check(cat, [(e.kind, e.fields, e.es) for e in events] == [(TRAILERS, TRAIL, 1)], repr(events))
    rep.check(cat, c.capacity(s1) == (False, 0), "closed stream capacity")
    rep.check(cat, c.capacity(s3) == (False, 65525), "open stream capacity %r" % (c.capacity(s3),))
    # Trailers-only response (gRPC error) on stream 3.
    only = RESP + [(b"grpc-status", b"13"), (b"grpc-message", b"boom")]
    events, _ = c.step(response(srv, s3, only, end_stream=True))
    rep.check(cat, [(e.kind, e.fields, e.es) for e in events] == [(HEADERS, only, 1)], repr(events))
    # Interim response, then final, with padding and priority on HEADERS.
    s5 = open_stream(c, rep, cat, end_stream=True)
    events, _ = c.step(response(srv, s5, [(b":status", b"103"), (b"link", b"</a>")]))
    rep.check(cat, kinds(events) == [(NONE, 0, 0)], "interim %r" % events)
    blk = srv.block(RESP)
    payload = bytes([3]) + struct.pack(">IB", 1, 16) + blk + b"\x00" * 3
    events, _ = c.step(F(T_HEADERS, END_HEADERS | PADDED | PRIORITY_FLAG, s5, payload))
    rep.check(cat, [(e.kind, e.fields) for e in events] == [(HEADERS, RESP)], repr(events))
    events, _ = c.step(F(T_DATA, PADDED | END_STREAM, s5, bytes([2]) + b"abc" + b"\x00\x00"))
    rep.check(cat, [(e.kind, e.data, e.es) for e in events] == [(DATA, b"abc", 1)], repr(events))
    c.flush()
    rep.check(cat, not c.chk.errors, "; ".join(c.chk.errors))


def scenario_continuation(h, rep):
    cat = "engine-continuation"
    c = fresh(h, rep, cat)
    srv = Server()
    s = open_stream(c, rep, cat, end_stream=True)
    fields = RESP + [(b"x-long-%d" % i, b"v" * 300) for i in range(20)]
    blk = srv.block(fields)
    cuts = [0, 7, 1000, 4000, len(blk)]
    data = F(T_HEADERS, 0, s, blk[cuts[0]:cuts[1]])
    for i in range(1, len(cuts) - 1):
        last = i == len(cuts) - 2
        data += F(T_CONT, END_HEADERS if last else 0, s, blk[cuts[i]:cuts[i + 1]])
    events, _ = c.step(data)
    rep.check(cat, [(e.kind, e.fields) for e in events[-1:]] == [(HEADERS, fields)]
              and kinds(events[:-1]) == [(NONE, 0, 0)] * 3, repr(events))
    # A header block in many one-octet pieces, within the CONTINUATION bound.
    s2 = open_stream(c, rep, cat, end_stream=True)
    blk = srv.block(RESP)
    data = F(T_HEADERS, 0, s2, blk[:1]) + b"".join(
        F(T_CONT, END_HEADERS if i == len(blk) - 1 else 0, s2, blk[i:i + 1]) for i in range(1, len(blk)))
    events, _ = c.step(data)
    rep.check(cat, events[-1].kind == HEADERS and events[-1].fields == RESP, repr(events[-2:]))
    # Request header blocks above the peer's frame size are split.
    big = REQ + [(b"x-big", bytes(random.Random(5).randrange(128, 256) for _ in range(40000)))]
    code, s3, out = c.request(big, end_stream=True)
    frames, rest = h2ref.read_frames(out)
    rep.check(cat, code == SENT and [k for (_, k, _, _, _) in frames] == [T_HEADERS, T_CONT, T_CONT]
              and all(n <= 16384 for (n, _, _, _, _) in frames) and not rest,
              "split %r" % [(n, k, fl) for (n, k, fl, _, _) in frames])
    c.flush()
    rep.check(cat, not c.chk.errors, "; ".join(c.chk.errors))


def scenario_limits(h, rep):
    cat = "engine-limits"
    srv = Server()
    # CONTINUATION flood
    c = fresh(h, rep, cat)
    s = open_stream(c, rep, cat, end_stream=True)
    data = F(T_HEADERS, 0, s, srv.block(RESP)[:1]) + F(T_CONT, 0, s, b"") * 65
    expect_conn_error(c, rep, cat, data, 11)
    # Header block above the block capacity
    c = fresh(h, rep, cat)
    srv = Server()
    s = open_stream(c, rep, cat, end_stream=True)
    data = F(T_HEADERS, 0, s, b"\x00" * 16000) + F(T_CONT, 0, s, b"\x00" * 1000)
    expect_conn_error(c, rep, cat, data, 11)
    # Frame inside a header block
    c = fresh(h, rep, cat)
    srv = Server()
    s = open_stream(c, rep, cat, end_stream=True)
    data = F(T_HEADERS, 0, s, srv.block(RESP)[:1]) + F(T_PING, 0, 0, b"12345678")
    expect_conn_error(c, rep, cat, data, 1)
    # Frame larger than SETTINGS_MAX_FRAME_SIZE
    c = fresh(h, rep, cat)
    expect_conn_error(c, rep, cat, F(T_DATA, 0, 1, b"\x00" * 16385), 6)
    # Idle-frame flood: PRIORITY frames
    c = fresh(h, rep, cat)
    pri = F(T_PRIORITY, 0, 1, struct.pack(">IB", 0, 16))
    events, _ = c.step(pri * 4000)
    events2, _ = c.step(pri * 4000)
    ok = all(e.kind == NONE for e in events + events2)
    rep.check(cat, ok, "priority %r" % (events[-1:],))
    expect_conn_error(c, rep, cat, pri * 2001, 11)
    # Empty DATA flood on an open stream
    c = fresh(h, rep, cat)
    srv = Server()
    s = open_stream(c, rep, cat, end_stream=True)
    c.step(response(srv, s))
    expect_conn_error(c, rep, cat, F(T_DATA, 0, s, b"") * 10001, 11)
    # PING flood meets backpressure: replies stay bounded and all are answered.
    c = fresh(h, rep, cat)
    pings = b"".join(F(T_PING, 0, 0, struct.pack(">Q", i)) for i in range(50))
    events, left = c.step(pings)
    rep.check(cat, kinds(events) == [(NONE, 0, 0)] * 50 and left == 0, repr(events[-2:]))
    c.flush()
    rep.check(cat, not c.chk.pings and not c.chk.errors, "unanswered %d %r" % (len(c.chk.pings), c.chk.errors))
    events, left = c.step(pings, auto_flush=False)
    rep.check(cat, events[-1].kind == FLUSH and len(events) == 5 and left == 17 * 46,
              "no backpressure %r left %d" % (events[-2:], left))
    # SETTINGS flood meets the same backpressure.
    c = fresh(h, rep, cat)
    events, left = c.step(F(T_SETTINGS, 0, 0, b"") * 40)
    rep.check(cat, kinds(events) == [(SETTINGS, 0, 0)] * 40, repr(events[-2:]))
    c.flush()
    rep.check(cat, c.chk.unacked == 0 and not c.chk.errors, "unacked %d" % c.chk.unacked)


def scenario_protocol_errors(h, rep):
    cat = "engine-protocol-errors"
    cases = [
        ("push promise", lambda srv: F(T_PUSH, END_HEADERS, 1, struct.pack(">I", 2) + srv.block(RESP)), 1, True),
        ("push enabled", lambda srv: F(T_SETTINGS, 0, 0, settings_payload([(2, 1)])), 1, False),
        ("initial window too large", lambda srv: F(T_SETTINGS, 0, 0, settings_payload([(4, 1 << 31)])), 3, False),
        ("max frame too small", lambda srv: F(T_SETTINGS, 0, 0, settings_payload([(5, 16383)])), 1, False),
        ("max frame too large", lambda srv: F(T_SETTINGS, 0, 0, settings_payload([(5, 1 << 24)])), 1, False),
        ("settings length", lambda srv: F(T_SETTINGS, 0, 0, b"\x00" * 5), 6, False),
        ("settings on stream", lambda srv: F(T_SETTINGS, 0, 1, b""), 1, False),
        ("settings ack payload", lambda srv: F(T_SETTINGS, ACK, 0, b"\x00" * 6), 6, False),
        ("ping length", lambda srv: F(T_PING, 0, 0, b"1234567"), 6, False),
        ("ping on stream", lambda srv: F(T_PING, 0, 1, b"12345678"), 1, False),
        ("goaway on stream", lambda srv: F(T_GOAWAY, 0, 1, b"\x00" * 8), 1, False),
        ("goaway short", lambda srv: F(T_GOAWAY, 0, 0, b"\x00" * 7), 6, False),
        ("window zero", lambda srv: F(T_WINDOW, 0, 0, struct.pack(">I", 0)), 1, False),
        ("window length", lambda srv: F(T_WINDOW, 0, 0, b"\x00\x00\x01"), 6, False),
        ("window overflow", lambda srv: F(T_WINDOW, 0, 0, struct.pack(">I", MAX_WINDOW - 65535 + 1)), 3, False),
        ("rst length", lambda srv: F(T_RST, 0, 1, b"\x00\x00\x08"), 6, True),
        ("rst on stream 0", lambda srv: F(T_RST, 0, 0, b"\x00\x00\x00\x08"), 1, False),
        ("rst on idle", lambda srv: F(T_RST, 0, 9, b"\x00\x00\x00\x08"), 1, False),
        ("data on stream 0", lambda srv: F(T_DATA, 0, 0, b"x"), 1, False),
        ("data on idle", lambda srv: F(T_DATA, 0, 7, b"x"), 1, False),
        ("headers on even", lambda srv: response(srv, 2), 1, False),
        ("headers on idle", lambda srv: response(srv, 5), 1, False),
        ("continuation alone", lambda srv: F(T_CONT, END_HEADERS, 1, srv.block(RESP)), 1, True),
        ("bad hpack", lambda srv: F(T_HEADERS, END_HEADERS, 1, b"\xff\xff\xff\xff\xff\xff\x7f"), 9, True),
        ("bad padding", lambda srv: F(T_DATA, PADDED, 1, b"\x05abc"), 1, True),
        ("data beyond window", lambda srv: b"".join(F(T_DATA, 0, 1, b"\x00" * 16384) for _ in range(4))
         + F(T_DATA, 0, 1, b"\x00" * 4), 3, True),
    ]
    for name, make, code, needs_stream in cases:
        c = fresh(h, rep, cat)
        srv = Server()
        if needs_stream:
            s = open_stream(c, rep, cat)
            if name == "data beyond window":
                c.step(response(srv, s))
        expect_conn_error(c, rep, cat + "/" + name, make(srv), code)
    # The first frame must be SETTINGS.
    c = Client(h)
    c.flush()
    expect_conn_error(c, rep, cat + "/first frame", F(T_PING, 0, 0, b"12345678"), 1)


def scenario_stream_errors(h, rep):
    cat = "engine-stream-errors"
    bad = [
        ("uppercase", [(b":status", b"200"), (b"Content-Type", b"x")]),
        ("no status", [(b"content-type", b"x")]),
        ("status twice", [(b":status", b"200"), (b":status", b"200")]),
        ("pseudo after regular", [(b"a", b"b"), (b":status", b"200")]),
        ("request pseudo", [(b":status", b"200"), (b":path", b"/")]),
        ("connection header", [(b":status", b"200"), (b"connection", b"close")]),
        ("te gzip", [(b":status", b"200"), (b"te", b"gzip")]),
        ("status 101", [(b":status", b"101")]),
        ("status letters", [(b":status", b"2x0")]),
        ("value newline", [(b":status", b"200"), (b"a", b"b\nc")]),
        ("value space", [(b":status", b"200"), (b"a", b" b")]),
    ]
    for name, fields in bad:
        c = fresh(h, rep, cat)
        srv = Server()
        s = open_stream(c, rep, cat)
        events, _ = c.step(response(srv, s, fields))
        rep.check(cat + "/" + name, kinds(events) == [(STREAM_ERROR, s, 1)], repr(events))
        c.flush()
        rep.check(cat + "/" + name, c.chk.resets == [(s, 1)], "resets %r" % c.chk.resets)
        # Frames still in flight for the reset stream are ignored; the table stays in sync.
        events, _ = c.step(F(T_DATA, END_STREAM, s, b"late") + response(srv, s, RESP))
        rep.check(cat + "/" + name, kinds(events) == [(NONE, 0, 0), (NONE, 0, 0)], repr(events))
    # Trailers without END_STREAM; pseudo-header in trailers; DATA before HEADERS.
    for name, data_fn in [
        ("trailers open", lambda srv, s: response(srv, s) + response(srv, s, TRAIL)),
        ("pseudo in trailers", lambda srv, s: response(srv, s) + response(srv, s, [(b":status", b"200")], True)),
        ("data first", lambda srv, s: F(T_DATA, 0, s, b"x")),
        ("data after end", lambda srv, s: response(srv, s, RESP, False) + F(T_DATA, END_STREAM, s, b"")
         + F(T_DATA, 0, s, b"x")),
        ("window zero", lambda srv, s: F(T_WINDOW, 0, s, struct.pack(">I", 0))),
        ("window overflow", lambda srv, s: F(T_WINDOW, 0, s, struct.pack(">I", MAX_WINDOW - 65535 + 1))),
        ("self dependency", lambda srv, s: F(T_PRIORITY, 0, s, struct.pack(">IB", s, 1))),
        ("priority length", lambda srv, s: F(T_PRIORITY, 0, s, b"\x00" * 4)),
    ]:
        c = fresh(h, rep, cat)
        srv = Server()
        s = open_stream(c, rep, cat)
        events, _ = c.step(data_fn(srv, s))
        err = [e for e in events if e.kind not in (NONE, HEADERS, DATA)]
        want_code = {"data after end": 5, "window overflow": 3, "priority length": 6}.get(name, 1)
        rep.check(cat + "/" + name, kinds(err) == [(STREAM_ERROR, s, want_code)], repr(events))
        c.flush()
        rep.check(cat + "/" + name, c.chk.resets == [(s, want_code)], "resets %r" % c.chk.resets)
    # Stream receive window exceeded while the connection window has room.
    c = fresh(h, rep, cat, cw=1 << 20)
    srv = Server()
    s = open_stream(c, rep, cat)
    c.step(response(srv, s))
    events, _ = c.step(b"".join(F(T_DATA, 0, s, b"\x00" * 16384) for _ in range(3))
                       + F(T_DATA, 0, s, b"\x00" * 16383) + F(T_DATA, 0, s, b"\x00\x00"))
    rep.check(cat + "/stream window", events[-1].kind == STREAM_ERROR and events[-1].code == 3,
              repr(events[-2:]))


def scenario_flow(h, rep):
    cat = "engine-flow"
    c = fresh(h, rep, cat)
    srv = Server()
    s = open_stream(c, rep, cat)
    c.step(response(srv, s))
    # Receiving: no update before half the window is used, then both levels refill.
    c.step(F(T_DATA, 0, s, b"\x00" * 10000))
    out = c.flush()
    rep.check(cat, out == b"", "early update %s" % out.hex())
    c.step(F(T_DATA, 0, s, b"\x00" * 16384) + F(T_DATA, 0, s, b"\x00" * 16384))
    out = c.flush()
    frames, _ = h2ref.read_frames(out)
    ups = [(st, int.from_bytes(p, "big")) for (n, k, fl, st, p) in frames if k == T_WINDOW]
    rep.check(cat, sorted(ups) == [(0, 42768), (s, 42768)], "updates %r" % ups)
    # Sending: frames of at most the peer's frame size, blocked at the window, resumed on
    # WINDOW_UPDATE.
    body = bytes(range(256)) * 400
    sent = 0
    sizes = []
    while True:
        code, n, out = c.data(s, body[sent:], end_stream=True)
        if code != SENT:
            break
        sizes.append(n)
        sent += n
    rep.check(cat, code == SEND_BLOCKED and sent == 65535 and max(sizes) == 16384,
              "sent %d sizes %r code %d" % (sent, sizes, code))
    rep.check(cat, c.capacity(s) == (False, 0), "capacity %r" % (c.capacity(s),))
    events, _ = c.step(F(T_WINDOW, 0, 0, struct.pack(">I", 50000)) + F(T_WINDOW, 0, s, struct.pack(">I", 30000)))
    rep.check(cat, kinds(events) == [(WINDOW, 0, 0), (WINDOW, s, 0)], repr(events))
    rep.check(cat, c.capacity(s) == (False, 30000), "capacity %r" % (c.capacity(s),))
    code, n, out = c.data(s, body[sent:], end_stream=True, room=9 + 1000)
    rep.check(cat, code == SENT and n == 1000, "room-limited %d %d" % (code, n))
    sent += n
    # SETTINGS_INITIAL_WINDOW_SIZE shifts open stream windows, possibly below zero.
    events, _ = c.step(F(T_SETTINGS, 0, 0, settings_payload([(4, 1000)])))
    rep.check(cat, kinds(events) == [(SETTINGS, 0, 0)], repr(events))
    rep.check(cat, c.capacity(s) == (False, 0), "shifted capacity %r" % (c.capacity(s),))
    events, _ = c.step(F(T_SETTINGS, 0, 0, settings_payload([(4, 200000), (5, 20000)])))
    cap = c.capacity(s)
    rep.check(cat, cap == (False, min(50000 - 1000, 30000 - 1000 - 64535 + 199000)), "capacity %r" % (cap,))
    code, n, out = c.data(s, body[sent:], end_stream=True)
    rep.check(cat, code == SENT and n == 20000, "larger frames %d %d" % (code, n))
    c.flush()
    rep.check(cat, not c.chk.errors, "; ".join(c.chk.errors))
    # Large connection window: the first flush grants the difference.
    c = Client(h, 65535, 1 << 20, 16384)
    out = c.flush()
    frames, _ = h2ref.read_frames(out[24:])
    ups = [(st, int.from_bytes(p, "big")) for (n, k, fl, st, p) in frames if k == T_WINDOW]
    rep.check(cat, ups == [(0, (1 << 20) - 65535)], "initial conn update %r" % ups)


def scenario_control(h, rep):
    cat = "engine-control"
    c = fresh(h, rep, cat)
    srv = Server()
    # Our PING and its acknowledgement.
    rep.check(cat, c.ping(b"abcdefgh"), "ping refused")
    rep.check(cat, not c.ping(b"zzzzzzzz"), "second ping accepted")
    out = c.flush()
    rep.check(cat, F(T_PING, 0, 0, b"abcdefgh") in out, out.hex())
    events, _ = c.step(F(T_PING, ACK, 0, b"zzzzzzzz") + F(T_PING, ACK, 0, b"abcdefgh"))
    rep.check(cat, kinds(events) == [(NONE, 0, 0), (PONG, 0, 0)], repr(events))
    # Server PING
    events, _ = c.step(F(T_PING, 0, 0, b"srvping!"))
    out = c.flush()
    rep.check(cat, out == F(T_PING, ACK, 0, b"srvping!"), out.hex())
    # Server reset of an open stream; then frames for it are ignored.
    s = open_stream(c, rep, cat)
    events, _ = c.step(F(T_RST, 0, s, struct.pack(">I", 8)))
    rep.check(cat, kinds(events) == [(RESET, s, 8)], repr(events))
    events, _ = c.step(F(T_WINDOW, 0, s, struct.pack(">I", 5)))
    rep.check(cat, kinds(events) == [(NONE, 0, 0)], repr(events))
    # Client reset
    s2 = open_stream(c, rep, cat)
    rep.check(cat, c.reset(s2, 8), "reset refused")
    rep.check(cat, not c.reset(s2, 8), "second reset accepted")
    out = c.flush()
    rep.check(cat, F(T_RST, 0, s2, struct.pack(">I", 8)) in out, out.hex())
    # DATA for the reset stream still counts against the connection window and is credited.
    events, _ = c.step(F(T_DATA, 0, s2, b"\x00" * 16384) * 2 + F(T_DATA, 0, s2, b"\x00" * 1000))
    rep.check(cat, kinds(events) == [(NONE, 0, 0)] * 3, repr(events))
    out = c.flush()
    frames, _ = h2ref.read_frames(out)
    rep.check(cat, [(k, st) for (n, k, fl, st, p) in frames] == [(T_WINDOW, 0)], repr(frames))
    # Concurrency limit from the server, then GOAWAY.
    c = fresh(h, rep, cat, server_settings=[(3, 2)])
    a = open_stream(c, rep, cat)
    b = open_stream(c, rep, cat)
    code, s3, _ = c.request(REQ)
    rep.check(cat, code == SEND_LIMIT, "limit %d" % code)
    events, _ = c.step(F(T_GOAWAY, 0, 0, struct.pack(">II", a, 0) + b"bye"))
    rep.check(cat, [(e.kind, e.stream, e.code, e.data) for e in events] == [(GOAWAY, a, 0, b"bye")], repr(events))
    rep.check(cat, c.capacity(b) == (False, 0) and c.capacity(a) == (False, 65535), "after goaway")
    code, _, _ = c.request(REQ)
    rep.check(cat, code == SEND_CLOSED, "request after GOAWAY %d" % code)
    events, _ = c.step(response(srv, a, RESP, True))
    rep.check(cat, kinds(events) == [(HEADERS, a, 0)], repr(events))
    # Our own GOAWAY
    c = fresh(h, rep, cat)
    c.goaway(0)
    out = c.flush()
    rep.check(cat, out == F(T_GOAWAY, 0, 0, struct.pack(">II", 0, 0)), out.hex())
    code, _, _ = c.request(REQ)
    rep.check(cat, code == SEND_CLOSED, "request after own GOAWAY %d" % code)
    # No room: nothing is written and nothing changes.
    c = fresh(h, rep, cat)
    code, _, out = c.request(REQ, room=20)
    rep.check(cat, code == SEND_BLOCKED and out == b"", "no room %d" % code)
    # 32 streams at once, then the slot limit.
    ids = [open_stream(c, rep, cat, end_stream=True) for _ in range(32)]
    code, _, _ = c.request(REQ)
    rep.check(cat, ids == list(range(1, 65, 2)) and code == SEND_LIMIT, "slots %r %d" % (ids[-2:], code))
    events, _ = c.step(response(srv, ids[0], RESP + TRAIL, True))
    code, s, _ = c.request(REQ)
    rep.check(cat, code == SENT and s == 65, "slot reuse %d %d" % (code, s))
    # Invalid request lists are refused.
    for name, fields in [("no method", REQ[1:]), ("upper", REQ + [(b"X-A", b"1")]),
                         ("late pseudo", REQ[2:] + REQ[:2]), ("connection", REQ + [(b"connection", b"x")]),
                         ("empty path", [(b":method", b"GET"), (b":scheme", b"https"), (b":path", b"")])]:
        code, _, _ = c.request(fields)
        rep.check(cat + "/invalid request", code == SEND_INVALID, "%s %d" % (name, code))
    c.flush()
    rep.check(cat, not c.chk.errors, "; ".join(c.chk.errors))


def scenario_partial(h, rep):
    """Frames fed one octet at a time give the same events as whole frames."""
    cat = "engine-partial"
    c = fresh(h, rep, cat)
    srv = Server()
    s = open_stream(c, rep, cat, end_stream=True)
    data = response(srv, s) + F(T_DATA, 0, s, b"hello") + response(srv, s, TRAIL, True)
    got = []
    for i in range(len(data)):
        events, left = c.step(data[i:i + 1])
        got += events
    rep.check(cat, [(e.kind, e.data, e.fields) for e in got]
              == [(HEADERS, None, RESP), (DATA, b"hello", None), (TRAILERS, None, TRAIL)], repr(got))


# ---------------------------------------------------------------------------------------
# Randomized sessions

TOKEN = b"abcdefghijklmnopqrstuvwxyz0123456789-_"


def rand_fields(rng, n):
    out = []
    for _ in range(n):
        name = b"x-" + bytes(rng.choice(TOKEN) for _ in range(rng.randint(1, 12)))
        value = bytes(rng.randrange(33, 127) for _ in range(rng.randint(0, 60)))
        out.append((name, value))
    return out


def random_session(h, rep, rng):
    cat = "engine-random-session"
    sw = rng.choice([65535, 100000, 1 << 20])
    cw = rng.choice([65535, 1 << 20, 1 << 24])
    server_settings = []
    if rng.random() < 0.5:
        server_settings.append((4, rng.choice([1000, 65535, 300000])))
    if rng.random() < 0.5:
        server_settings.append((5, rng.choice([16384, 20000, 1 << 20])))
    if rng.random() < 0.3:
        server_settings.append((1, rng.choice([0, 256, 4096])))
    c = fresh(h, rep, cat, sw=sw, cw=cw, server_settings=server_settings)
    srv = Server(rng)
    expected = []
    got = []

    def feed(data):
        # Random chunking exercises partial frames.
        pos = 0
        while pos < len(data):
            n = rng.choice([1, 9, 50, 1000, 20000, len(data)])
            events, left = c.step(data[pos:pos + n])
            got.extend(e for e in events if e.kind != FLUSH)
            pos += n
        if rng.random() < 0.7:
            c.flush()

    # Requests, some with bodies sent while flow control allows.
    n = rng.randint(1, 8)
    streams = []
    for _ in range(n):
        fields = REQ + rand_fields(rng, rng.randint(0, 6))
        es = rng.random() < 0.4
        code, s, _ = c.request(fields, es)
        rep.check(cat, code == SENT, "request %d" % code)
        streams.append(s)
        if not es:
            body = bytes(rng.randrange(256) for _ in range(rng.choice([0, 10, 5000, 70000])))
            sent = 0
            while True:
                code, k, _ = c.data(s, body[sent:], end_stream=True)
                if code != SENT:
                    break
                sent += k
                if sent == len(body):
                    break
    # Server scripts: per stream, a list of frames; header blocks stay contiguous.
    scripts = {}
    for s in streams:
        frames = []
        resp = RESP + rand_fields(rng, rng.randint(0, 8))
        frames.append(("headers", s, resp, False))
        for _ in range(rng.randint(0, 5)):
            frames.append(("data", s, bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 100, 3000, 16384]))), False))
        if rng.random() < 0.7:
            frames.append(("headers", s, [(b"grpc-status", b"0")] + rand_fields(rng, rng.randint(0, 3)), True))
        else:
            frames.append(("data", s, b"end", True))
        scripts[s] = frames
    order = []
    pools = {s: list(f) for s, f in scripts.items()}
    while pools:
        s = rng.choice(list(pools))
        order.append(pools[s].pop(0))
        if not pools[s]:
            del pools[s]
    max_frame = c.chk.peer_max_frame if False else 16384
    for item in order:
        kind, s, payload, es = item
        # Noise frames that report nothing (or a window/settings/pong event).
        r = rng.random()
        if r < 0.1:
            p = struct.pack(">Q", rng.randrange(1 << 64))
            feed(F(T_PING, 0, 0, p))
            expected.append((NONE, 0, 0, 0, None, None))
        elif r < 0.15:
            feed(F(T_PRIORITY, 0, s, struct.pack(">IB", 0, 16)))
            expected.append((NONE, 0, 0, 0, None, None))
        elif r < 0.2:
            feed(F(0xFA, rng.randrange(256), rng.randrange(1 << 31), b"ignored"))
            expected.append((NONE, 0, 0, 0, None, None))
        elif r < 0.25:
            feed(F(T_WINDOW, 0, 0, struct.pack(">I", 1000)))
            expected.append((WINDOW, 0, 0, 0, None, None))
        if kind == "headers":
            blk = srv.block(payload)
            pieces = []
            if rng.random() < 0.3 and len(blk) > 2:
                cut = sorted(rng.sample(range(1, len(blk)), min(3, len(blk) - 1)))
                bounds = [0] + cut + [len(blk)]
                pieces = [blk[bounds[i]:bounds[i + 1]] for i in range(len(bounds) - 1)]
            else:
                pieces = [blk]
            flags0 = END_STREAM if es else 0
            first = pieces[0]
            if rng.random() < 0.3:
                pad = rng.randint(0, 20)
                first = bytes([pad]) + first + b"\x00" * pad
                flags0 |= PADDED
            if len(pieces) == 1:
                flags0 |= END_HEADERS
            data = F(T_HEADERS, flags0, s, first)
            for i, p in enumerate(pieces[1:]):
                data += F(T_CONT, END_HEADERS if i == len(pieces) - 2 else 0, s, p)
                expected.append((NONE, 0, 0, 0, None, None))
            feed(data)
            expected.append((TRAILERS if es else HEADERS, s, 0, 1 if es else 0, None, payload))
        else:
            # Respect the client's receive windows as the checker sees them.
            while True:
                st = c.chk.streams[s]
                room = min(c.chk.conn_recv, st["recv"])
                if room >= len(payload) + 30:
                    break
                c.flush()
                st = c.chk.streams[s]
                if min(c.chk.conn_recv, st["recv"]) < len(payload) + 30:
                    rep.check(cat, False, "client never reopened its window (%d %d)"
                              % (c.chk.conn_recv, st["recv"]))
                    return
            flags = END_STREAM if es else 0
            body = payload
            if rng.random() < 0.2 and len(payload) + 22 <= 16384:
                pad = rng.randint(0, 20)
                body = bytes([pad]) + payload + b"\x00" * pad
                flags |= PADDED
            feed(F(T_DATA, flags, s, body))
            if payload or es:
                expected.append((DATA, s, 0, 1 if es else 0, payload, None))
            else:
                expected.append((NONE, 0, 0, 0, None, None))
    c.flush()
    want = expected
    have = [(e.kind, e.stream, e.code, e.es, e.data, e.fields) for e in got]
    if not rep.check(cat, have == want, "events differ at %s" % first_diff(have, want)):
        return
    rep.check(cat + "-output", not c.chk.errors, "; ".join(c.chk.errors))


def first_diff(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return "%d: got %r want %r" % (i, short(x), short(y))
    return "length %d vs %d" % (len(a), len(b))


def short(t):
    return tuple(v[:20] if isinstance(v, (bytes, list)) else v for v in t)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=11)
    ap.add_argument("--sessions", type=int, default=200)
    ap.add_argument("--bin", default=os.environ.get("H2_HARNESS", str(DEFAULT_BIN)))
    args = ap.parse_args()
    rng = random.Random(args.seed)
    rep = Report()
    h = Harness(Path(args.bin))
    try:
        scenario_exchange(h, rep)
        scenario_continuation(h, rep)
        scenario_limits(h, rep)
        scenario_protocol_errors(h, rep)
        scenario_stream_errors(h, rep)
        scenario_flow(h, rep)
        scenario_control(h, rep)
        scenario_partial(h, rep)
        for _ in range(args.sessions):
            random_session(h, rep, rng)
    finally:
        h.close()
    total_bad = 0
    groups = {}
    for cat in sorted(rep.counts):
        good, bad = rep.counts[cat]
        top = cat.split("/")[0]
        g = groups.setdefault(top, [0, 0])
        g[0] += good
        g[1] += bad
        total_bad += bad
    for top in sorted(groups):
        print("%-32s %6d pass %4d fail" % (top, groups[top][0], groups[top][1]))
    for f in rep.failures:
        print("FAIL", f)
    sys.exit(1 if total_bad else 0)


if __name__ == "__main__":
    main()
