#!/opt/homebrew/bin/python3.12
"""Request-smuggling probe for libraries/http1.

Drives the library's own checked native conformance binary (op 3: parse a request
head, decide the framing, decode the body) with hand-built messages, and compares the
outcome with what this reviewer expects from RFC 9112 and a strict front proxy
(nginx 1.25+). The expectations here are written independently of the library's
reference.py.

Each case is (name, raw bytes, expect) where expect is
  "refuse"            the parser must return a negative code at the head or framing stage,
  ("len", n)          accept with Content-Length n,
  ("chunked", body)   accept as chunked and decode to exactly `body`,
  ("none",)           accept with no body,
  "either"            informational (RFC allows both; printed, never a failure).

Usage: python3.12 smuggle.py [path-to-http1_conformance]
Exit status 1 when any case contradicts its expectation.
"""

import os
import struct
import subprocess
import sys

BIN = (sys.argv[1] if len(sys.argv) > 1 else
       "/Users/takemiyamakoto/soramitsudev/makoto/libraries/http1/conformance/target/debug/http1_conformance")


def rec(op, params, data):
    p = list(params) + [0] * (4 - len(params))
    return bytes([op]) + struct.pack("<IIIII", *p, len(data)) + data


def req(head_lines, body=b"", version=b"HTTP/1.1", line=b"POST / "):
    return line + version + b"\r\n" + b"".join(l + b"\r\n" for l in head_lines) + b"\r\n" + body


H = b"Host: a"
CASES = []


def case(name, raw, expect):
    CASES.append((name, raw, expect))


# --- Content-Length forms -------------------------------------------------------
case("CL plain", req([H, b"Content-Length: 3"], b"abc"), ("len", 3))
case("CL leading zeros", req([H, b"Content-Length: 003"], b"abc"), ("len", 3))
case("CL plus sign", req([H, b"Content-Length: +3"], b"abc"), "refuse")
case("CL minus", req([H, b"Content-Length: -1"], b"abc"), "refuse")
case("CL list same", req([H, b"Content-Length: 3, 3"], b"abc"), "refuse")
case("CL list diff", req([H, b"Content-Length: 3, 4"], b"abc"), "refuse")
case("CL inner space", req([H, b"Content-Length: 3 3"], b"abc"), "refuse")
case("CL hex", req([H, b"Content-Length: 0x3"], b"abc"), "refuse")
case("CL empty", req([H, b"Content-Length:"], b"abc"), "refuse")
case("CL u64 max+1", req([H, b"Content-Length: 18446744073709551616"], b""), "refuse")
case("CL dup equal", req([H, b"Content-Length: 3", b"Content-Length: 3"], b"abc"), "either")
case("CL dup diff", req([H, b"Content-Length: 3", b"Content-Length: 4"], b"abcd"), "refuse")
case("CL dup 3/03", req([H, b"Content-Length: 3", b"Content-Length: 03"], b"abc"), "either")
case("CL nbsp", req([H, b"Content-Length: 3\xa0"], b"abc"), "refuse")
case("CL vtab", req([H, b"Content-Length:\x0b3"], b"abc"), "refuse")
case("CL space before colon", req([H, b"Content-Length : 3"], b"abc"), "refuse")
case("CL obs-fold", req([H, b"Content-Length:", b" 3"], b"abc"), "refuse")
case("CL on GET", req([H, b"Content-Length: 3"], b"abc", line=b"GET / "), ("len", 3))
case("CL in HTTP/1.0", req([b"Content-Length: 3"], b"abc", version=b"HTTP/1.0"), ("len", 3))

# --- Transfer-Encoding forms ----------------------------------------------------
CH = b"3\r\nabc\r\n0\r\n\r\n"
case("TE chunked", req([H, b"Transfer-Encoding: chunked"], CH), ("chunked", b"abc"))
case("TE Chunked case", req([H, b"Transfer-Encoding: ChUnKeD"], CH), ("chunked", b"abc"))
case("TE tab lead", req([H, b"Transfer-Encoding:\tchunked"], CH), ("chunked", b"abc"))
case("TE trailing ws", req([H, b"Transfer-Encoding: chunked \t"], CH), ("chunked", b"abc"))
case("TE + CL", req([H, b"Transfer-Encoding: chunked", b"Content-Length: 3"], CH), "refuse")
case("CL + TE", req([H, b"Content-Length: 3", b"Transfer-Encoding: chunked"], CH), "refuse")
case("TE twice", req([H, b"Transfer-Encoding: chunked", b"Transfer-Encoding: chunked"], CH), "refuse")
case("TE list", req([H, b"Transfer-Encoding: chunked, chunked"], CH), "refuse")
case("TE gzip,chunked", req([H, b"Transfer-Encoding: gzip, chunked"], CH), "refuse")
case("TE chunked,identity", req([H, b"Transfer-Encoding: chunked, identity"], CH), "refuse")
case("TE identity", req([H, b"Transfer-Encoding: identity"], CH), "refuse")
case("TE empty", req([H, b"Transfer-Encoding:"], CH), "refuse")
case("TE xchunked", req([H, b"Transfer-Encoding: xchunked"], CH), "refuse")
case("TE quoted", req([H, b'Transfer-Encoding: "chunked"'], CH), "refuse")
case("TE nbsp", req([H, b"Transfer-Encoding: chunked\xa0"], CH), "refuse")
case("TE obs-fold", req([H, b"Transfer-Encoding:", b" chunked"], CH), "refuse")
case("TE space before colon", req([H, b"Transfer-Encoding : chunked"], CH), "refuse")
case("TE in HTTP/1.0", req([b"Transfer-Encoding: chunked"], CH, version=b"HTTP/1.0"), "refuse")
case("TE underscore (ordinary field)", req([H, b"Transfer_Encoding: chunked"], b""), ("none",))
case("TE on GET", req([H, b"Transfer-Encoding: chunked"], CH, line=b"GET / "), ("chunked", b"abc"))

# --- Line endings and bytes in the head -----------------------------------------
case("bare LF line end", b"POST / HTTP/1.1\nHost: a\r\nContent-Length: 3\r\n\r\nabc", "refuse")
case("bare LF field end", b"POST / HTTP/1.1\r\nHost: a\nContent-Length: 3\r\n\r\nabc", "refuse")
case("bare LF final", b"POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\nabc", "refuse")
case("bare CR", b"POST / HTTP/1.1\r\nHost: a\rContent-Length: 3\r\n\r\nabc", "refuse")
case("NUL in value", req([H, b"X: a\x00b", b"Content-Length: 3"], b"abc"), "refuse")
case("NUL in name", req([H, b"X\x00: ab", b"Content-Length: 3"], b"abc"), "refuse")
case("8-bit in value", req([H, b"X: caf\xe9", b"Content-Length: 3"], b"abc"), ("len", 3))
case("8-bit in name", req([H, b"X\xe9: a", b"Content-Length: 3"], b"abc"), "refuse")
case("8-bit in target", b"POST /\xe9 HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n", "refuse")
case("DEL in value", req([H, b"X: a\x7fb", b"Content-Length: 3"], b"abc"), "refuse")
case("leading CRLF before request", b"\r\n\r\n" + req([H, b"Content-Length: 3"], b"abc"), ("len", 3))
case("leading LF before request", b"\n" + req([H, b"Content-Length: 3"], b"abc"), "refuse")
case("leading SP field", b"POST / HTTP/1.1\r\n Host: a\r\nContent-Length: 0\r\n\r\n", "refuse")
case("double SP in request line", b"POST  / HTTP/1.1\r\nHost: a\r\n\r\n", "refuse")
case("trailing SP request line", b"POST / HTTP/1.1 \r\nHost: a\r\n\r\n", "refuse")
case("tab separator request line", b"POST\t/ HTTP/1.1\r\nHost: a\r\n\r\n", "refuse")
case("HTTP/1.2", b"POST / HTTP/1.2\r\nHost: a\r\n\r\n", "refuse")
case("HTTP/0.9 form", b"GET /\r\n\r\n", "refuse")
case("lowercase version", b"POST / http/1.1\r\nHost: a\r\n\r\n", "refuse")
case("fragment in target", b"GET /a#b HTTP/1.1\r\nHost: a\r\n\r\n", "refuse")
case("backslash in target", b"GET /a\\b HTTP/1.1\r\nHost: a\r\n\r\n", "refuse")

# --- Chunked body forms ---------------------------------------------------------
TE = [H, b"Transfer-Encoding: chunked"]
case("chunk ext", req(TE, b"3;foo=bar\r\nabc\r\n0\r\n\r\n"), ("chunked", b"abc"))
case("chunk ext quoted", req(TE, b'3;foo="b;a r"\r\nabc\r\n0\r\n\r\n'), ("chunked", b"abc"))
case("chunk BWS before ;", req(TE, b"3 ;foo\r\nabc\r\n0\r\n\r\n"), ("chunked", b"abc"))
case("chunk size trailing SP", req(TE, b"3 \r\nabc\r\n0\r\n\r\n"), "refuse")
case("chunk size bare LF", req(TE, b"3\nabc\r\n0\r\n\r\n"), "refuse")
case("chunk data bare LF", req(TE, b"3\r\nabc\n0\r\n\r\n"), "refuse")
case("chunk ext bare LF", req(TE, b"3;a\nabc\r\n0\r\n\r\n"), "refuse")
case("chunk ext quoted LF", req(TE, b'3;a="\n"\r\nabc\r\n0\r\n\r\n'), "refuse")
case("chunk size 0x", req(TE, b"0x3\r\nabc\r\n0\r\n\r\n"), "refuse")
case("chunk size sign", req(TE, b"+3\r\nabc\r\n0\r\n\r\n"), "refuse")
case("chunk size neg", req(TE, b"-3\r\nabc\r\n0\r\n\r\n"), "refuse")
case("chunk leading zeros", req(TE, b"0003\r\nabc\r\n0\r\n\r\n"), ("chunked", b"abc"))
case("chunk size overflow 17 hex", req(TE, b"10000000000000003\r\nabc\r\n0\r\n\r\n"), "refuse")
case("chunk size u64 max", req(TE, b"ffffffffffffffff\r\nabc\r\n0\r\n\r\n"), "refuse")
case("chunk data too long", req(TE, b"3\r\nabcd\r\n0\r\n\r\n"), "refuse")
case("chunk data short", req(TE, b"3\r\nab\r\n0\r\n\r\n"), "refuse")
case("last chunk no final CRLF", req(TE, b"0\r\n"), "either")
case("trailer field", req(TE, b"3\r\nabc\r\n0\r\nX: y\r\n\r\n"), ("chunked", b"abc"))
case("trailer obs-fold", req(TE, b"3\r\nabc\r\n0\r\nX: y\r\n z\r\n\r\n"), "refuse")
case("trailer no colon", req(TE, b"3\r\nabc\r\n0\r\nXy\r\n\r\n"), "refuse")
case("trailer bare LF", req(TE, b"3\r\nabc\r\n0\r\nX: y\n\r\n"), "refuse")
case("trailer space before colon", req(TE, b"3\r\nabc\r\n0\r\nX : y\r\n\r\n"), "refuse")
case("chunk size CR CR LF", req(TE, b"3\r\r\nabc\r\n0\r\n\r\n"), "refuse")
case("chunk size uppercase hex", req(TE, b"A\r\n0123456789\r\n0\r\n\r\n"), ("chunked", b"0123456789"))


def parse(line):
    t = line.split(" ")
    return t


def main():
    payload = b"".join(rec(3, [4096, 96, 1 << 20, 4096 + (8192 << 16)], raw) for _, raw, _ in CASES)
    out = subprocess.run([BIN], input=payload, capture_output=True, timeout=120)
    lines = out.stdout.decode("latin-1").split("\n")
    bad = 0
    for i, (name, raw, expect) in enumerate(CASES):
        line = lines[i] if i < len(lines) else "<missing>"
        t = line.split(" ")
        head = int(t[0])
        kind = int(t[1]) if len(t) > 1 else None
        verdict = "ok"
        if expect == "refuse":
            refused = head < 0 or (kind is not None and kind < 0) or (
                kind == 2 and len(t) > 6 and int(t[6]) < 0)
            # chunked result is the field after the flags
            if kind == 2:
                cres = int(t[6])
                refused = refused or cres < 0
            if not refused:
                verdict = "ACCEPTED (expected refusal)"
        elif expect == "either":
            verdict = "info"
        else:
            if head <= 0 or kind is None or kind < 0:
                verdict = "REFUSED (expected acceptance)"
            elif expect[0] == "len" and not (kind == 1 and int(t[2]) == expect[1]):
                verdict = "WRONG FRAMING"
            elif expect[0] == "chunked":
                if kind != 2 or int(t[6]) != 1 or t[9] != expect[1].hex():
                    verdict = "WRONG CHUNKED"
            elif expect[0] == "none" and kind != 0:
                verdict = "WRONG FRAMING"
        if verdict not in ("ok", "info"):
            bad += 1
        print(f"{verdict:30} {name:34} -> {line}")
    print(f"exit {out.returncode}; {bad} contradicting cases of {len(CASES)}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
