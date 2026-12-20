#!/opt/homebrew/bin/python3.12
"""Chunked-body overhead amplification in libraries/http1 (h1_chunked.mkt).

The decoder bounds each chunk-size line by max_line (extensions and leading zeros
included) and the decoded bytes by max_body, but nothing bounds the wire bytes per
decoded byte. A body limit of B therefore admits about B * max_line wire bytes: with
the services' 4 KiB line limit, a 1 MiB body limit lets one request stream ~4 GiB of
chunk-size lines through the decoder. Go fixed the same class as CVE-2023-39326
(net/http refuses a chunked body whose overhead exceeds its data by a large margin).

Each record goes through the library's own conformance binary, op 3 (request head,
framing, chunked decode). The harness caps one record at 65,535 bytes, so the
demonstration uses max_body = 16 and shows ~61 KB of wire accepted for 15 data bytes.

  python3.12 chunk_ext.py [path-to-http1_conformance]
Exit status 1 when the amplified bodies are accepted (the finding reproduces).
"""
import struct
import subprocess
import sys

BIN = (sys.argv[1] if len(sys.argv) > 1 else
       "/Users/takemiyamakoto/soramitsudev/makoto/libraries/http1/conformance/target/debug/http1_conformance")

MAX_LINE = 4096
MAX_TRAILER = 8192
MAX_BODY = 16


def rec(op, params, data):
    assert len(data) <= 65535
    return bytes([op]) + struct.pack("<IIIII", *params, len(data)) + data


def request(body):
    return (b"POST /v1/transfer HTTP/1.1\r\nHost: api.example\r\n"
            b"Transfer-Encoding: chunked\r\n\r\n" + body)


def run(cases):
    params = [8192, 96, MAX_BODY, MAX_LINE + (MAX_TRAILER << 16)]
    payload = b"".join(rec(3, params, request(b)) for _, b in cases)
    out = subprocess.run([BIN], input=payload, capture_output=True).stdout.decode().splitlines()
    return out


def main():
    ext = b";" + b"x" * (MAX_LINE - 16)            # one extension filling the line limit
    zeros = b"0" * (MAX_LINE - 16) + b"1"           # leading zeros filling the line limit
    n = 15
    cases = [
        ("control: 15 one-byte chunks, no extensions", b"".join(b"1\r\nA\r\n" for _ in range(n)) + b"0\r\n\r\n"),
        ("15 one-byte chunks, each with a ~4 KiB extension",
         b"".join(b"1" + ext + b"\r\nA\r\n" for _ in range(n)) + b"0\r\n\r\n"),
        ("15 one-byte chunks, each size written with ~4 KiB of leading zeros",
         b"".join(zeros + b"\r\nA\r\n" for _ in range(n)) + b"0\r\n\r\n"),
        ("one data byte, then a last-chunk with a 3 KB extension",
         b"1\r\nA\r\n0;" + b"y" * 3000 + b"\r\n\r\n"),
    ]
    out = run(cases)
    amplified = 0
    for (name, body), line in zip(cases, out):
        fields = line.split()
        # head, kind (2 = chunked), length, keep-alive, host, expect, chunked result
        # (1 = complete), wire bytes consumed (st[1]), decoded bytes (st[2]), hex body
        accepted = len(fields) >= 10 and int(fields[0]) > 0 and fields[1] == "2" and fields[6] == "1"
        data = int(fields[8]) if accepted else 0
        ratio = len(body) / max(data, 1)
        print(f"{name}\n    wire body {len(body)} bytes, max_body {MAX_BODY}, harness: {line[:90]}"
              f"{'...' if len(line) > 90 else ''}\n    decoded {data} bytes, wire/decoded {ratio:.0f}x")
        if accepted and ratio > 100:
            amplified += 1
    print(f"{amplified} amplified bodies accepted under max_body={MAX_BODY}")
    return 1 if amplified else 0


if __name__ == "__main__":
    sys.exit(main())
