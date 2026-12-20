"""Interop: frames and HPACK blocks written by a real client (curl with nghttp2), replayed
through the Makoto frame and HPACK decoders.

Usage:
  K=/path/to/kamotsu
  $K --package conformance/harness build
  python3.12 -B conformance/interop/curl_capture.py [--bin PATH]

A Python listener on 127.0.0.1 answers curl (`--http2-prior-knowledge`, several requests
on one connection, so nghttp2 indexes fields in its dynamic table and refers back to them)
and records every octet curl sends. The capture is then split into frames by the harness
(`F`) and each header block decoded by the harness (`D`, one table for the connection);
both are compared with conformance/h2ref.py and with the header values curl was given.
"""

import argparse
import os
import socket
import struct
import subprocess
import sys
import threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

import h2ref  # noqa: E402
import engine  # noqa: E402
from compare import command, parse_decode_line, ref_body, run  # noqa: E402

CURL = "/usr/bin/curl"
PREFACE = engine.PREFACE
F = h2ref.frame


def serve(listener, capture, done):
    conn, _ = listener.accept()
    conn.settimeout(10)
    enc = h2ref.Encoder(4096, None)
    buf = b""
    sent_settings = False
    try:
        while True:
            data = conn.recv(65536)
            if not data:
                break
            capture.append(data)
            buf += data
            if not sent_settings and len(buf) >= 24:
                conn.sendall(F(4, 0, 0, b""))
                sent_settings = True
                buf = buf[24:]
            frames, buf = h2ref.read_frames(buf)
            for n, kind, flags, stream, payload in frames:
                if kind == 4 and not flags & 1:
                    conn.sendall(F(4, 1, 0, b""))
                elif kind == 6 and not flags & 1:
                    conn.sendall(F(6, 1, 0, payload))
                elif kind in (0, 1) and flags & 1:
                    blk = enc.encode([(b":status", b"200"), (b"content-type", b"text/plain")], engine.plain)
                    conn.sendall(F(1, 4, stream, blk) + F(0, 1, stream, b"ok\n"))
                elif kind == 7:
                    raise StopIteration
    except (StopIteration, socket.timeout, ConnectionError):
        pass
    finally:
        conn.close()
        done.set()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", default=os.environ.get("H2_HARNESS", str(engine.DEFAULT_BIN)))
    args = ap.parse_args()
    listener = socket.socket()
    listener.bind(("127.0.0.1", 0))
    listener.listen(1)
    port = listener.getsockname()[1]
    capture = []
    done = threading.Event()
    t = threading.Thread(target=serve, args=(listener, capture, done), daemon=True)
    t.start()
    base = "http://127.0.0.1:%d" % port
    headers = ["x-niue-trace: 4bf92f3577b34da6a3ce929d0e0e4736", "authorization: Bearer test-only-token",
               "x-long: " + "abcdefghij" * 300, "accept-encoding: gzip, deflate"]
    cmd = [CURL, "--http2-prior-knowledge", "-s", "-S", "-o", "/dev/null", "-o", "/dev/null",
           "-o", "/dev/null", "-o", "/dev/null"]
    for h in headers:
        cmd += ["-H", h]
    cmd += ["-d", "x" * 5000, base + "/a", base + "/b/c?d=e", base + "/f", base + "/a"]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    done.wait(10)
    listener.close()
    data = b"".join(capture)
    rep = engine.Report()
    rep.check("curl-capture", proc.returncode == 0 and data[:24] == PREFACE,
              "curl exit %d %s" % (proc.returncode, proc.stderr[-300:]))
    body = data[24:]
    frames, rest = h2ref.read_frames(body)
    # Frame split through the harness.
    lines = run(Path(args.bin), [command("F", body)])
    want = "F"
    for n, kind, flags, stream, payload in frames:
        item = " [%d %d %d %d" % (n, kind, flags, stream)
        if kind in (0, 1):
            b = ref_body(kind, flags, payload)
            item += (" ok %d %d %d" % b[1:]) if b[0] == "ok" else (" err %d" % b[1])
        want += item + "]"
    if rest:
        want += (" rest %d" % len(rest)) if len(rest) < 9 else (" partial %d" % len(rest))
    rep.check("curl-frames", lines[0] == want, "\nwant %s\ngot  %s" % (want[:300], lines[0][:300]))
    # Header blocks through the harness decoder, one table for the connection.
    blocks = []
    cur = None
    for n, kind, flags, stream, payload in frames:
        if kind == 1:
            b = ref_body(kind, flags, payload)
            start, pad = b[1], b[2]
            cur = [payload[start:len(payload) - pad]]
            if flags & 4:
                blocks.append(b"".join(cur))
                cur = None
        elif kind == 9 and cur is not None:
            cur.append(payload)
            if flags & 4:
                blocks.append(b"".join(cur))
                cur = None
    dec = h2ref.Decoder(4096, 1 << 20)
    cmds = [command("T", struct.pack(">H", 4096))] + [command("D", b) for b in blocks]
    lines = run(Path(args.bin), cmds)[1:]
    indexed_refs = 0
    for blk, line in zip(blocks, lines):
        want_fields = dec.decode(blk)
        status, size, got, table = parse_decode_line(line)
        rep.check("curl-hpack", status == 0 and got == want_fields and table == dec.table.entries
                  and size == dec.table.size, "block %s -> %s" % (blk[:40].hex(), line[:200]))
        indexed_refs += sum(1 for x in blk if x >= 0xBE)  # rough: dynamic-table references
        names = {n for n, _ in got}
        for h in headers:
            n, v = h.split(": ", 1)
            rep.check("curl-hpack-values", (n.encode(), v.encode()) in got, "missing %s" % n)
        rep.check("curl-hpack-values", b":path" in names and b"user-agent" in names, repr(names))
    rep.check("curl-hpack-blocks", len(blocks) == 4, "%d header blocks" % len(blocks))
    print("captured %d octets, %d frames, %d header blocks, final table %d octets"
          % (len(data), len(frames), len(blocks), dec.table.size))
    bad = 0
    for cat in sorted(rep.counts):
        good, b = rep.counts[cat]
        bad += b
        print("%-32s %4d pass %3d fail" % (cat, good, b))
    for f in rep.failures:
        print("FAIL", f)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
