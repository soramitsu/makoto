#!/opt/homebrew/bin/python3.12
"""Sweep for the review F3 fix in libraries/http1 (h1_chunked.mkt).

After the fix, every chunk-size line may spend 16 bytes plus twice its chunk's size;
the excess is carried and the body is refused once it passes CHUNK_OVERHEAD_SLACK
(1024). So for any accepted body
    sum(size-line bytes) <= 1024 + 16 * (chunks + 1) + 2 * decoded
and its wire bytes (trailers excluded) are at most 1024 + 23 * decoded + 36.

This drives the library's conformance binary (op 3, as chunk_ext.py does) with
bodies made of m chunks of c bytes, each size line carrying an x-byte extension or
x leading zeros, and a last chunk with a y-byte extension. It checks the bound on
every accepted body and that every body over the slack is refused.

  python3.12 chunk_overhead_bound.py [path-to-http1_conformance]
Exit status 0 when every case keeps the bound.
"""
import struct
import subprocess
import sys

BIN = (sys.argv[1] if len(sys.argv) > 1 else
       "/Users/takemiyamakoto/soramitsudev/makoto/libraries/http1/conformance/target/debug/http1_conformance")
MAX_LINE, MAX_TRAILER, MAX_BODY, SLACK = 4096, 8192, 1 << 20, 1024


def rec(params, data):
    assert len(data) <= 65535
    return bytes([3]) + struct.pack("<IIIII", *params, len(data)) + data


def request(body):
    return b"POST /v1/transfer HTTP/1.1\r\nHost: api.example\r\nTransfer-Encoding: chunked\r\n\r\n" + body


def body_of(c, m, x, y, zeros):
    lines = []
    out = b""
    for _ in range(m):
        size = b"%x" % c
        line = (b"0" * x + size) if zeros else (size + (b";" + b"e" * (x - 1) if x else b""))
        lines.append(len(line))
        out += line + b"\r\n" + b"A" * c + b"\r\n"
    last = b"0" + (b";" + b"y" * (y - 1) if y else b"")
    lines.append(len(last))
    return out + last + b"\r\n\r\n", lines


def excess(lines, c):
    e = 0
    for i, n in enumerate(lines):
        size = c if i < len(lines) - 1 else 0
        e = max(0, e + n - (16 + 2 * size))
        if e > SLACK:
            return True
    return False


def main():
    cases = []
    for c in (1, 2, 4, 16, 64, 256, 1024):
        for x in (0, 8, 17, 18, 19, 32, 64, 128, 256, 512, 1024, 1041, 2048, 4000):
            for y in (0, 500, 1040, 1041):
                for zeros in (False, True):
                    m = max(1, min(4096 // c, 60000 // (x + c + 16)))
                    body, lines = body_of(c, m, x, y, zeros)
                    if len(request(body)) > 65535:
                        continue
                    cases.append((c, m, x, y, zeros, body, lines))
    params = [8192, 96, MAX_BODY, MAX_LINE + (MAX_TRAILER << 16)]
    payload = b"".join(rec(params, request(b)) for *_, b, _ in cases)
    out = subprocess.run([BIN], input=payload, capture_output=True)
    lines_out = out.stdout.decode().splitlines()
    bad = 0
    accepted = refused = 0
    worst = 0.0
    for (c, m, x, y, zeros, body, lines), line in zip(cases, lines_out):
        f = line.split()
        ok = len(f) >= 9 and f[6] == "1"
        over = excess(lines, c)
        decoded = int(f[8]) if ok else 0
        if ok:
            accepted += 1
            line_bytes = sum(lines)
            bound_lines = SLACK + 16 * len(lines) + 2 * decoded
            bound_wire = SLACK + 23 * decoded + 36
            if over or line_bytes > bound_lines or len(body) > bound_wire:
                bad += 1
                print(f"BOUND c={c} m={m} x={x} y={y} zeros={zeros}: wire {len(body)} lines {line_bytes} "
                      f"decoded {decoded} -> {line[:60]}")
            if decoded >= 64:
                worst = max(worst, len(body) / decoded)
        else:
            refused += 1
            if not over or f[6:7] != ["-35"]:
                bad += 1
                print(f"REFUSED c={c} m={m} x={x} y={y} zeros={zeros}: expected accept -> {line[:60]}")
    print(f"{len(cases)} bodies: {accepted} accepted within the bound, {refused} refused with -35; "
          f"worst wire/decoded for decoded >= 64: {worst:.1f}x; {bad} violations; harness exit {out.returncode}")
    return 0 if bad == 0 and out.returncode == 0 and len(lines_out) == len(cases) else 1


if __name__ == "__main__":
    sys.exit(main())
