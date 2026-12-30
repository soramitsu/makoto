"""Hand-written differential corpus: well-formed and malformed messages.

Run: python3.12 corpus.py [--binary PATH]
"""

import argparse
import sys

from harness import (
    OP_CHUNKED_SPLIT,
    OP_CORS,
    OP_FIELDS,
    OP_REQUEST,
    OP_REQUEST_BODY,
    OP_RESPONSE,
    OP_RESPONSE_BODY,
    OP_TARGET,
    OP_WRITE,
    DEFAULT_BINARY,
    compare,
)

LIMITS = (8192, 4096, 64)  # head bytes, line bytes, field count


def req(name, data, limits=LIMITS):
    return (name, OP_REQUEST, limits, data)


REQUEST_HEADS = [
    req("minimal", b"GET / HTTP/1.1\r\n\r\n"),
    req("http10", b"GET / HTTP/1.0\r\n\r\n"),
    req("host", b"GET /healthz HTTP/1.1\r\nHost: localhost:8080\r\n\r\n"),
    req("fields", b"POST /v1/x?y=1 HTTP/1.1\r\nHost: a\r\nContent-Type: application/json\r\n"
        b"Content-Length: 2\r\n\r\n{}"),
    req("ows", b"GET / HTTP/1.1\r\nX-A:   padded \t \r\nX-B:\r\nX-C: \r\n\r\n"),
    req("obs-text value", b"GET / HTTP/1.1\r\nX-A: caf\xc3\xa9\r\n\r\n"),
    req("leading crlf", b"\r\n\r\nGET / HTTP/1.1\r\n\r\n"),
    req("leading lf", b"\nGET / HTTP/1.1\r\n\r\n"),
    req("asterisk", b"OPTIONS * HTTP/1.1\r\nHost: a\r\n\r\n"),
    req("absolute form", b"GET http://example.org/a?b HTTP/1.1\r\n\r\n"),
    req("authority form", b"CONNECT example.org:443 HTTP/1.1\r\n\r\n"),
    req("incomplete 1", b"GET / HTTP/1.1\r\n"),
    req("incomplete 2", b"GET / HTTP/1.1\r\nHost: a\r\n\r"),
    req("incomplete 3", b"GET / HT"),
    req("incomplete cr", b"GET / HTTP/1.1\r"),
    req("empty", b""),
    req("only crlf", b"\r\n"),
    req("bare lf request line", b"GET / HTTP/1.1\nHost: a\r\n\r\n"),
    req("bare lf field", b"GET / HTTP/1.1\r\nHost: a\n\r\n"),
    req("bare lf end", b"GET / HTTP/1.1\r\nHost: a\r\n\n"),
    req("bare cr", b"GET / HTTP/1.1\r\nHost: a\rb\r\n\r\n"),
    req("nul in value", b"GET / HTTP/1.1\r\nX: a\x00b\r\n\r\n"),
    req("del in value", b"GET / HTTP/1.1\r\nX: a\x7fb\r\n\r\n"),
    req("ctl in value", b"GET / HTTP/1.1\r\nX: a\x01b\r\n\r\n"),
    req("vt in value", b"GET / HTTP/1.1\r\nX: a\x0bb\r\n\r\n"),
    req("obs-fold", b"GET / HTTP/1.1\r\nX: a\r\n b\r\n\r\n"),
    req("obs-fold tab", b"GET / HTTP/1.1\r\nX: a\r\n\tb\r\n\r\n"),
    req("ws before first field", b"GET / HTTP/1.1\r\n Host: a\r\n\r\n"),
    req("ws before colon", b"GET / HTTP/1.1\r\nHost : a\r\n\r\n"),
    req("tab before colon", b"GET / HTTP/1.1\r\nHost\t: a\r\n\r\n"),
    req("no colon", b"GET / HTTP/1.1\r\nHost a\r\n\r\n"),
    req("empty name", b"GET / HTTP/1.1\r\n: a\r\n\r\n"),
    req("bad name byte", b"GET / HTTP/1.1\r\nHo(st: a\r\n\r\n"),
    req("utf8 name", b"GET / HTTP/1.1\r\nH\xc3\xb6st: a\r\n\r\n"),
    req("double space method", b"GET  / HTTP/1.1\r\n\r\n"),
    req("tab separator", b"GET\t/ HTTP/1.1\r\n\r\n"),
    req("lowercase version", b"GET / http/1.1\r\n\r\n"),
    req("http2", b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"),
    req("http12", b"GET / HTTP/1.2\r\n\r\n"),
    req("http09", b"GET /\r\n\r\n"),
    req("version extra", b"GET / HTTP/1.11\r\n\r\n"),
    req("version short", b"GET / HTTP/1.\r\n\r\n"),
    req("trailing space", b"GET / HTTP/1.1 \r\n\r\n"),
    req("empty method", b" / HTTP/1.1\r\n\r\n"),
    req("bad method byte", b"G@T / HTTP/1.1\r\n\r\n"),
    req("fragment", b"GET /a#b HTTP/1.1\r\n\r\n"),
    req("quote in target", b"GET /a\"b HTTP/1.1\r\n\r\n"),
    req("space in target", b"GET /a b HTTP/1.1\r\n\r\n"),
    req("utf8 target", b"GET /caf\xc3\xa9 HTTP/1.1\r\n\r\n"),
    req("brace target", b"GET /{x} HTTP/1.1\r\n\r\n"),
    req("backslash target", b"GET /a\\b HTTP/1.1\r\n\r\n"),
    req("percent target", b"GET /a%20b HTTP/1.1\r\n\r\n"),
    req("head limit exact", b"GET / HTTP/1.1\r\n\r\n", (18, 64, 4)),
    req("head limit minus one", b"GET / HTTP/1.1\r\n\r\n", (17, 64, 4)),
    req("head limit partial", b"GET / HTTP/1.1\r\n", (10, 64, 4)),
    req("line limit exact", b"GET / HTTP/1.1\r\nX: 12345\r\n\r\n", (64, 14, 4)),
    req("line limit over", b"GET / HTTP/1.1\r\nX: 1234567890123\r\n\r\n", (64, 14, 4)),
    req("request line over", b"GET /aaaaaaaaaaaaaa HTTP/1.1\r\n\r\n", (64, 14, 4)),
    req("field count exact", b"GET / HTTP/1.1\r\nA: 1\r\nB: 2\r\n\r\n", (64, 64, 2)),
    req("field count over", b"GET / HTTP/1.1\r\nA: 1\r\nB: 2\r\nC: 3\r\n\r\n", (64, 64, 2)),
    req("zero field limit", b"GET / HTTP/1.1\r\nA: 1\r\n\r\n", (64, 64, 0)),
    req("zero limits", b"GET / HTTP/1.1\r\n\r\n", (0, 0, 0)),
    req("header injection", b"GET / HTTP/1.1\r\nX: a\r\nContent-Length: 5\r\n\r\n"),
    req("response line as request", b"HTTP/1.1 200 OK\r\n\r\n"),
    req("garbage", b"\x16\x03\x01\x02\x00\x01\x00\x01\xfc\x03\x03"),
    req("pipelined", b"GET /a HTTP/1.1\r\n\r\nGET /b HTTP/1.1\r\n\r\n"),
]


# ---------------------------------------------------------------------------
# Response heads


def resp(name, data, limits=LIMITS):
    return (name, OP_RESPONSE, limits, data)


RESPONSE_HEADS = [
    resp("ok", b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi"),
    resp("empty reason", b"HTTP/1.1 204 \r\n\r\n"),
    resp("no reason space", b"HTTP/1.1 204\r\n\r\n"),
    resp("http 1.0", b"HTTP/1.0 404 Not Found\r\nServer: x\r\n\r\n"),
    resp("http 2.0", b"HTTP/2.0 200 OK\r\n\r\n"),
    resp("lower-case version", b"http/1.1 200 OK\r\n\r\n"),
    resp("status 99", b"HTTP/1.1 099 Low\r\n\r\n"),
    resp("status 600", b"HTTP/1.1 600 High\r\n\r\n"),
    resp("status 100", b"HTTP/1.1 100 Continue\r\n\r\n"),
    resp("status 599", b"HTTP/1.1 599 Edge\r\n\r\n"),
    resp("two-digit status", b"HTTP/1.1 20 OK\r\n\r\n"),
    resp("four-digit status", b"HTTP/1.1 2000 OK\r\n\r\n"),
    resp("letter in status", b"HTTP/1.1 2a0 OK\r\n\r\n"),
    resp("reason with obs-text", b"HTTP/1.1 200 \xe3\x81\x82\r\n\r\n"),
    resp("reason with tab", b"HTTP/1.1 200 O\tK\r\n\r\n"),
    resp("reason with NUL", b"HTTP/1.1 200 O\x00K\r\n\r\n"),
    resp("leading CRLF refused", b"\r\nHTTP/1.1 200 OK\r\n\r\n"),
    resp("bare LF", b"HTTP/1.1 200 OK\nA: b\r\n\r\n"),
    resp("bare CR", b"HTTP/1.1 200 OK\rA: b\r\n\r\n"),
    resp("obs-fold", b"HTTP/1.1 200 OK\r\nA: b\r\n c\r\n\r\n"),
    resp("space before colon", b"HTTP/1.1 200 OK\r\nA : b\r\n\r\n"),
    resp("partial", b"HTTP/1.1 200 OK\r\nA: b\r\n"),
    resp("partial status line", b"HTTP/1.1 20"),
    resp("empty", b""),
    resp("double space", b"HTTP/1.1  200 OK\r\n\r\n"),
    resp("version only", b"HTTP/1.1\r\n\r\n"),
    resp("many fields", b"HTTP/1.1 200 OK\r\n" + b"".join(b"F%d: v\r\n" % i for i in range(5)) + b"\r\n",
         (8192, 4096, 4)),
    resp("head limit", b"HTTP/1.1 200 OK\r\nA: " + b"x" * 100 + b"\r\n\r\n", (64, 4096, 64)),
]

# ---------------------------------------------------------------------------
# Request messages: framing and smuggling


def body(name, data, max_body=1 << 20, limits=(4096 | (4096 << 16)), max_head=8192, max_fields=64):
    return (name, OP_REQUEST_BODY, (max_head, max_fields, max_body, limits), data)


H = b"POST /x HTTP/1.1\r\nHost: h\r\n"

REQUEST_BODIES = [
    body("no body", b"GET / HTTP/1.1\r\nHost: h\r\n\r\n"),
    body("content-length", H + b"Content-Length: 5\r\n\r\nhello"),
    body("content-length partial", H + b"Content-Length: 5\r\n\r\nhel"),
    body("content-length extra bytes", H + b"Content-Length: 2\r\n\r\nhello"),
    body("content-length zero", H + b"Content-Length: 0\r\n\r\n"),
    body("leading zeros", H + b"Content-Length: 0005\r\n\r\nhello"),
    body("64 digits", H + b"Content-Length: " + b"0" * 63 + b"5\r\n\r\nhello"),
    body("65 digits", H + b"Content-Length: " + b"0" * 64 + b"5\r\n\r\nhello"),
    body("1100 zeros", H + b"Content-Length: " + b"0" * 1100 + b"5\r\n\r\nhello"),
    body("plus sign", H + b"Content-Length: +5\r\n\r\nhello"),
    body("minus sign", H + b"Content-Length: -5\r\n\r\nhello"),
    body("hex length", H + b"Content-Length: 0x5\r\n\r\nhello"),
    body("empty length", H + b"Content-Length: \r\n\r\nhello"),
    body("list length", H + b"Content-Length: 5, 5\r\n\r\nhello"),
    body("space inside length", H + b"Content-Length: 5 5\r\n\r\nhello"),
    body("duplicate equal CL", H + b"Content-Length: 5\r\nContent-Length: 5\r\n\r\nhello"),
    body("duplicate different CL", H + b"Content-Length: 5\r\nContent-Length: 6\r\n\r\nhello!"),
    body("duplicate CL leading zero", H + b"Content-Length: 5\r\nContent-Length: 05\r\n\r\nhello"),
    body("CL u64 max", H + b"Content-Length: 18446744073709551615\r\n\r\n", max_body=(1 << 31) - 1),
    body("CL u64 overflow", H + b"Content-Length: 18446744073709551616\r\n\r\n"),
    body("CL huge", H + b"Content-Length: 99999999999999999999999999\r\n\r\n"),
    body("CL over limit", H + b"Content-Length: 11\r\n\r\nhello world", max_body=10),
    body("CL at limit", H + b"Content-Length: 10\r\n\r\nhelloworld", max_body=10),
    body("chunked", H + b"Transfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n"),
    body("chunked upper-case", H + b"Transfer-Encoding: CHUNKED\r\n\r\n1\r\nx\r\n0\r\n\r\n"),
    body("chunked two chunks", H + b"Transfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n2\r\nde\r\n0\r\n\r\n"),
    body("chunked hex size", H + b"Transfer-Encoding: chunked\r\n\r\nA\r\n0123456789\r\n0\r\n\r\n"),
    body("chunked lower hex", H + b"Transfer-Encoding: chunked\r\n\r\na\r\n0123456789\r\n0\r\n\r\n"),
    body("chunked extension", H + b"Transfer-Encoding: chunked\r\n\r\n5;name=value\r\nhello\r\n0\r\n\r\n"),
    body("chunked extension ws", H + b"Transfer-Encoding: chunked\r\n\r\n5 ;a\r\nhello\r\n0\r\n\r\n"),
    body("chunked ws without ext", H + b"Transfer-Encoding: chunked\r\n\r\n5 \r\nhello\r\n0\r\n\r\n"),
    body("chunked trailer", H + b"Transfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\nX-T: 1\r\n\r\n"),
    body("chunked trailer bad name", H + b"Transfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\nX T: 1\r\n\r\n"),
    body("chunked trailer too long", H + b"Transfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\nX-T: 123456789\r\n\r\n",
         limits=4096 | (8 << 16)),
    body("chunked size line too long", H + b"Transfer-Encoding: chunked\r\n\r\n00000001\r\nx\r\n0\r\n\r\n",
         limits=4 | (64 << 16)),
    body("chunked partial", H + b"Transfer-Encoding: chunked\r\n\r\n5\r\nhel"),
    # Review F3: size-line overhead beyond 16 + 2 * size per chunk, carried, over 1024.
    body("F3 extension flood", H + b"Transfer-Encoding: chunked\r\n\r\n"
         + b"".join(b"1;" + b"x" * 4080 + b"\r\nA\r\n" for _ in range(15)) + b"0\r\n\r\n", max_body=16),
    body("F3 leading-zero flood", H + b"Transfer-Encoding: chunked\r\n\r\n"
         + b"".join(b"0" * 4080 + b"1\r\nA\r\n" for _ in range(15)) + b"0\r\n\r\n", max_body=16),
    body("F3 last-chunk extension 3000", H + b"Transfer-Encoding: chunked\r\n\r\n1\r\nA\r\n0;" + b"y" * 3000
         + b"\r\n\r\n", max_body=16),
    body("F3 last-chunk extension at slack", H + b"Transfer-Encoding: chunked\r\n\r\n0;" + b"y" * 1038
         + b"\r\n\r\n"),
    body("F3 last-chunk extension over slack", H + b"Transfer-Encoding: chunked\r\n\r\n0;" + b"y" * 1039
         + b"\r\n\r\n"),
    body("F3 ten 100-byte excesses", H + b"Transfer-Encoding: chunked\r\n\r\n"
         + b"".join(b"1;" + b"e" * 116 + b"\r\nA\r\n" for _ in range(10)) + b"0\r\n\r\n"),
    body("F3 eleven 100-byte excesses", H + b"Transfer-Encoding: chunked\r\n\r\n"
         + b"".join(b"1;" + b"e" * 116 + b"\r\nA\r\n" for _ in range(11)) + b"0\r\n\r\n"),
    body("F3 large chunk pays back the excess", H + b"Transfer-Encoding: chunked\r\n\r\n"
         + b"".join(b"1;" + b"e" * 116 + b"\r\nA\r\n" for _ in range(10)) + b"258\r\n" + b"B" * 600
         + b"\r\n" + b"".join(b"1;" + b"e" * 116 + b"\r\nA\r\n" for _ in range(10)) + b"0\r\n\r\n"),
    body("F3 fixed-width sizes", H + b"Transfer-Encoding: chunked\r\n\r\n"
         + b"".join(b"00000001\r\nA\r\n" for _ in range(300)) + b"00000000\r\n\r\n"),
    body("F3 one-byte chunks", H + b"Transfer-Encoding: chunked\r\n\r\n"
         + b"".join(b"1\r\nA\r\n" for _ in range(2000)) + b"0\r\n\r\n"),
    body("chunked missing last chunk", H + b"Transfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n"),
    body("chunked bare LF after size", H + b"Transfer-Encoding: chunked\r\n\r\n5\nhello\r\n0\r\n\r\n"),
    body("chunked bad delimiter", H + b"Transfer-Encoding: chunked\r\n\r\n5\r\nhelloXX0\r\n\r\n"),
    body("chunked data longer than size", H + b"Transfer-Encoding: chunked\r\n\r\n3\r\nhello\r\n0\r\n\r\n"),
    body("chunked empty size", H + b"Transfer-Encoding: chunked\r\n\r\n\r\nhello\r\n0\r\n\r\n"),
    body("chunked negative size", H + b"Transfer-Encoding: chunked\r\n\r\n-5\r\nhello\r\n0\r\n\r\n"),
    body("chunked 0x prefix", H + b"Transfer-Encoding: chunked\r\n\r\n0x5\r\nhello\r\n0\r\n\r\n"),
    body("chunk-size overflow", H + b"Transfer-Encoding: chunked\r\n\r\n10000000000000000\r\nx\r\n0\r\n\r\n"),
    body("chunk-size u64 max", H + b"Transfer-Encoding: chunked\r\n\r\nffffffffffffffff\r\nx\r\n0\r\n\r\n"),
    body("chunk-size many leading zeros", H + b"Transfer-Encoding: chunked\r\n\r\n" + b"0" * 40 + b"1\r\nx\r\n0\r\n\r\n"),
    body("chunked over limit", H + b"Transfer-Encoding: chunked\r\n\r\n6\r\nhello!\r\n0\r\n\r\n", max_body=5),
    body("chunked sum over limit", H + b"Transfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n3\r\ndef\r\n0\r\n\r\n", max_body=5),
    body("CL.TE", H + b"Content-Length: 6\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\nG"),
    body("TE.CL", H + b"Transfer-Encoding: chunked\r\nContent-Length: 3\r\n\r\n8\r\nSMUGGLED\r\n0\r\n\r\n"),
    body("TE.TE duplicate", H + b"Transfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"),
    body("TE obfuscated space", H + b"Transfer-Encoding : chunked\r\n\r\n0\r\n\r\n"),
    body("TE obfuscated value", H + b"Transfer-Encoding: xchunked\r\n\r\n0\r\n\r\n"),
    body("TE list", H + b"Transfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n"),
    body("TE identity", H + b"Transfer-Encoding: identity\r\n\r\n"),
    body("TE chunked with tab", H + b"Transfer-Encoding:\tchunked\t\r\n\r\n0\r\n\r\n"),
    body("TE in HTTP/1.0", b"POST /x HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"),
    body("TE obs-fold", H + b"Transfer-Encoding:\r\n chunked\r\n\r\n0\r\n\r\n"),
    body("TE with NUL", H + b"Transfer-Encoding: chunked\x00\r\n\r\n0\r\n\r\n"),
    body("CL with NUL", H + b"Content-Length: 5\x00\r\n\r\nhello"),
    body("header injection CR in value", H + b"X-A: a\rContent-Length: 5\r\n\r\nhello"),
    body("header injection LF in value", H + b"X-A: a\nContent-Length: 5\r\n\r\nhello"),
    body("http 1.0 keep-alive", b"GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n"),
    body("http 1.0 close", b"GET / HTTP/1.0\r\n\r\n"),
    body("http 1.1 close", b"GET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"),
    body("connection list", b"GET / HTTP/1.1\r\nHost: h\r\nConnection: Upgrade, CLOSE\r\n\r\n"),
    body("connection both", b"GET / HTTP/1.0\r\nConnection: keep-alive\r\nConnection: close\r\n\r\n"),
    body("missing host 1.1", b"GET / HTTP/1.1\r\n\r\n"),
    body("missing host 1.0", b"GET / HTTP/1.0\r\n\r\n"),
    body("duplicate host", b"GET / HTTP/1.1\r\nHost: a\r\nHost: a\r\n\r\n"),
    body("host with port", b"GET / HTTP/1.1\r\nHost: example.test:8080\r\n\r\n"),
    body("host port too big", b"GET / HTTP/1.1\r\nHost: example.test:65536\r\n\r\n"),
    body("host ipv6", b"GET / HTTP/1.1\r\nHost: [::1]:443\r\n\r\n"),
    body("host with path", b"GET / HTTP/1.1\r\nHost: a/b\r\n\r\n"),
    body("host with userinfo", b"GET / HTTP/1.1\r\nHost: user@a\r\n\r\n"),
    body("empty host", b"GET / HTTP/1.1\r\nHost:\r\n\r\n"),
    body("expect continue", H + b"Expect: 100-continue\r\nContent-Length: 1\r\n\r\n"),
    body("expect upper", H + b"Expect: 100-Continue\r\nContent-Length: 1\r\n\r\n"),
]

# ---------------------------------------------------------------------------
# Response messages


def rbody(name, data, head_request=False, max_body=1 << 20, limits=(4096 | (4096 << 16))):
    return (name, OP_RESPONSE_BODY, (8192, 1 if head_request else 0, max_body, limits), data)


RESPONSE_BODIES = [
    rbody("length", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc"),
    rbody("close-delimited", b"HTTP/1.1 200 OK\r\n\r\nabc"),
    rbody("chunked", b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n"),
    rbody("HEAD with length", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\n", head_request=True),
    rbody("HEAD ignores bad CL", b"HTTP/1.1 200 OK\r\nContent-Length: x\r\n\r\n", head_request=True),
    rbody("204", b"HTTP/1.1 204 No Content\r\nContent-Length: 3\r\n\r\n"),
    rbody("304", b"HTTP/1.1 304 Not Modified\r\nContent-Length: 3\r\n\r\n"),
    rbody("100", b"HTTP/1.1 100 Continue\r\n\r\n"),
    rbody("response CL.TE", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"),
    rbody("response duplicate CL", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\nabcd"),
    rbody("response 1.0 TE", b"HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"),
    rbody("response 1.0 keep-alive", b"HTTP/1.0 200 OK\r\nConnection: keep-alive\r\nContent-Length: 0\r\n\r\n"),
    rbody("response close", b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 0\r\n\r\n"),
    rbody("response over limit", b"HTTP/1.1 200 OK\r\nContent-Length: 30\r\n\r\n", max_body=10),
]

# ---------------------------------------------------------------------------
# Field utilities (one field value per case)


def fv(name, data):
    return (name, OP_FIELDS, (), data)


FIELD_CASES = [
    fv("json", b"application/json"),
    fv("json charset", b"application/json; charset=utf-8"),
    fv("json upper", b"Application/JSON"),
    fv("json quoted param", b'application/json; charset="utf-8"'),
    fv("json quoted escape", b'application/json; a="x\\"y"'),
    fv("json unterminated quote", b'application/json; a="x'),
    fv("problem+json", b"application/problem+json"),
    fv("text/json", b"text/json"),
    fv("+json alone", b"application/+json"),
    fv("jsonx", b"application/jsonx"),
    fv("no subtype", b"application"),
    fv("empty subtype", b"application/"),
    fv("space before slash", b"application /json"),
    fv("empty param", b"application/json;"),
    fv("double semicolon", b"application/json;;"),
    fv("param without value", b"application/json; charset"),
    fv("param ws around equals", b"application/json; charset = utf-8"),
    fv("trailing space", b"application/json "),
    fv("bearer", b"Bearer abc.def-ghi"),
    fv("bearer lower scheme", b"bearer abc"),
    fv("bearer two spaces", b"Bearer  abc"),
    fv("bearer empty token", b"Bearer "),
    fv("bearer token with space", b"Bearer a b"),
    fv("bearer tab", b"Bearer\tabc"),
    fv("bearer obs-text", b"Bearer ab\xff"),
    fv("bearer only", b"Bearer"),
    fv("dpop", b"DPoP xyz"),
    fv("three parts", b"Bearer a b"),
    fv("auth tabs", b"Bearer\t\tabc"),
    fv("close list", b"keep-alive, Close"),
    fv("close empty elements", b" , ,close,"),
    fv("closed", b"closed"),
    fv("chunked list", b"gzip,chunked"),
    fv("host plain", b"example.test"),
    fv("host port", b"example.test:443"),
    fv("host empty port", b"example.test:"),
    fv("host six-digit port", b"example.test:123456"),
    fv("host pct", b"ex%41mple"),
    fv("host bad pct", b"ex%4"),
    fv("host ipv6", b"[2001:db8::1]"),
    fv("host empty brackets", b"[]"),
    fv("host unclosed bracket", b"[::1"),
    fv("host empty", b""),
    fv("cl", b"12345"),
    fv("cl max", b"18446744073709551615"),
    fv("cl overflow", b"18446744073709551616"),
    fv("cl empty", b""),
]

# ---------------------------------------------------------------------------
# Targets


def tg(name, data, pattern=0, qname=0, cap=4096):
    return (name, OP_TARGET, (pattern, qname, cap), data)


TARGET_CASES = [
    tg("healthz", b"/healthz"),
    tg("healthz slash", b"/healthz/"),
    tg("maker", b"/redemptions/op-1/maker", pattern=1),
    tg("maker encoded id", b"/redemptions/op%2D1/maker", pattern=1),
    tg("maker empty id", b"/redemptions//maker", pattern=1),
    tg("maker extra", b"/redemptions/a/b/maker", pattern=1),
    tg("kyc", b"/v1/kyc/submissions/abc?x=1", pattern=2),
    tg("statement", b"/validation-fee/accounts/acc/statement/head", pattern=3),
    tg("two caps", b"/a/b", pattern=4),
    tg("two caps trailing", b"/a/b/", pattern=4),
    tg("prefix", b"/v1/abc", pattern=5),
    tg("adjacent caps pattern", b"/ab", pattern=6),
    tg("unterminated pattern", b"/a/b", pattern=7),
    tg("too many caps", b"/a/b/c", pattern=8),
    tg("empty cap name", b"/x/y", pattern=9),
    tg("query id", b"/x?id=7&page=2", qname=0),
    tg("query repeated", b"/x?id=1&id=2&id", qname=0),
    tg("query page", b"/x?id=7&page=2", qname=1),
    tg("query plus name", b"/x?a+b=1", qname=2),
    tg("query pct name", b"/x?a%20b=1", qname=2),
    tg("query bad pct name", b"/x?q%zz=1&id=2", qname=0),
    tg("query bad pct value", b"/x?id=%zz", qname=0),
    tg("query empty pairs", b"/x?&&id=3&", qname=0),
    tg("query no value", b"/x?q", qname=3),
    tg("query equals in value", b"/x?q=a=b", qname=3),
    tg("pct path", b"/a%20b"),
    tg("pct slash", b"/a%2Fb"),
    tg("pct slash in query", b"/a?b=%2F"),
    tg("pct NUL", b"/a%00b"),
    tg("pct DEL", b"/a%7f"),
    tg("pct truncated", b"/a%2"),
    tg("pct bad hex", b"/a%g0"),
    tg("plus in path", b"/a+b"),
    tg("plus in query", b"/a?b=c+d"),
    tg("pct upper", b"/%E3%81%82"),
    tg("asterisk", b"*"),
    tg("absolute", b"http://example.test/x"),
    tg("authority", b"example.test:443"),
    tg("authority with at", b"user@example.test"),
    tg("empty", b""),
    tg("small out buffer", b"/abcdef", cap=3),
    tg("exact out buffer", b"/abc", cap=4),
    tg("zero out buffer", b"/", cap=0),
]

# ---------------------------------------------------------------------------
# Writer round trips


def wr(name, p0, mode, data=b"", split=0, cap=70000):
    return (name, OP_WRITE, (p0, mode, cap, split), data)


WRITER_CASES = []
for status in (100, 101, 200, 201, 204, 304, 400, 401, 404, 413, 415, 422, 429, 500, 503, 299, 599):
    for mode in (0, 1):
        WRITER_CASES.append(wr(f"status {status} mode {mode}", status, mode, b"abc{}", 3))
        WRITER_CASES.append(wr(f"status {status} empty body mode {mode}", status, mode, b"v", 1))
WRITER_CASES += [
    wr("status 99", 99, 0),
    wr("status 600", 600, 0),
    wr("status 99 vec", 99, 1),
    wr("header injection CRLF", 200, 0, b"a\r\nX-Evil: 1body", 13),
    wr("header injection LF vec", 200, 1, b"a\nb", 3),
    wr("value leading space", 200, 0, b" a", 2),
    wr("value trailing tab", 200, 0, b"a\t", 2),
    wr("value obs-text", 200, 0, b"\xe3\x81\x82", 3),
    wr("value NUL", 200, 0, b"a\x00", 2),
    wr("empty value", 200, 0, b"body", 0),
    wr("tiny buffer", 200, 0, b"body", 0, cap=10),
    wr("buffer one short", 200, 0, b"ab", 0, cap=50),
    wr("buffer exact", 200, 0, b"ab", 0, cap=51),
    wr("large body", 200, 0, b"x" * 60000, 0),
    wr("large body vec", 200, 1, b"y" * 60000, 0),
    wr("request get", 0, 2, b"t", 1),
    wr("request post body", 1, 2, b"tbody", 1),
    wr("request put with length", 2, 6, b"t", 1),
    wr("request delete vec", 3, 3, b"t", 1),
    wr("request post body vec", 1, 3, b"t{\"a\":1}", 1),
    wr("request bad method", 4, 2, b"t", 1),
    wr("request empty method", 5, 2, b"t", 1),
    wr("request bad method vec", 4, 3, b"t", 1),
]

# ---------------------------------------------------------------------------
# CORS


def cr(name, data, config):
    return (name, OP_CORS, (config,), data)


def pre(origin=None, method=b"POST", headers=None, verb=b"OPTIONS"):
    out = verb + b" /v1/x HTTP/1.1\r\nHost: api.niue.test\r\n"
    if origin is not None:
        out += b"Origin: " + origin + b"\r\n"
    if method is not None:
        out += b"Access-Control-Request-Method: " + method + b"\r\n"
    if headers is not None:
        out += b"Access-Control-Request-Headers: " + headers + b"\r\n"
    return out + b"\r\n"


W = b"https://wallet.niue.test"
O = b"https://operator.niue.test"
CORS_CASES = []
for cfg in range(5):
    CORS_CASES += [
        cr(f"cfg{cfg} preflight wallet", pre(W), cfg),
        cr(f"cfg{cfg} preflight operator", pre(O, b"PUT", b"authorization, content-type"), cfg),
        cr(f"cfg{cfg} preflight other origin", pre(b"https://evil.test"), cfg),
        cr(f"cfg{cfg} preflight no origin", pre(None), cfg),
        cr(f"cfg{cfg} preflight PATCH", pre(W, b"PATCH"), cfg),
        cr(f"cfg{cfg} preflight lower method", pre(W, b"post"), cfg),
        cr(f"cfg{cfg} preflight bad method token", pre(W, b"PO ST"), cfg),
        cr(f"cfg{cfg} preflight headers", pre(W, b"GET", b"Content-Type, X-Request-Id"), cfg),
        cr(f"cfg{cfg} preflight empty header element", pre(W, b"GET", b"content-type,,x"), cfg),
        cr(f"cfg{cfg} preflight bad header name", pre(W, b"GET", b"content type"), cfg),
        cr(f"cfg{cfg} preflight header not allowed", pre(O, b"GET", b"x-evil"), cfg),
        cr(f"cfg{cfg} options without ACRM", pre(W, None), cfg),
        cr(f"cfg{cfg} actual wallet", pre(W, None, None, b"GET"), cfg),
        cr(f"cfg{cfg} actual operator", pre(O, None, None, b"POST"), cfg),
        cr(f"cfg{cfg} actual other", pre(b"https://evil.test", None, None, b"GET"), cfg),
        cr(f"cfg{cfg} actual no origin", pre(None, None, None, b"GET"), cfg),
        cr(f"cfg{cfg} actual with ACRM", pre(W, b"POST", None, b"GET"), cfg),
        cr(f"cfg{cfg} origin case differs", pre(b"https://Wallet.niue.test"), cfg),
        cr(f"cfg{cfg} origin trailing slash", pre(W + b"/"), cfg),
        cr(f"cfg{cfg} lower-case options", pre(W, b"POST", None, b"options"), cfg),
    ]
CORS_CASES.append(cr("bad request head", b"OPTIONS /x HTTP/1.1\nHost: a\r\n\r\n", 0))

# ---------------------------------------------------------------------------
# Chunked decoding split invariance


def sp(name, data, step, max_body=1 << 20, max_line=4096, max_trailer=4096):
    return (name, OP_CHUNKED_SPLIT, (step, max_body, max_line, max_trailer), data)


CHUNKED_BODIES = [
    b"5\r\nhello\r\n0\r\n\r\n",
    b"3;a=b\r\nabc\r\n2 ; x\r\nde\r\n0\r\nX-T: 1\r\nY: 2\r\n\r\n",
    b"1\r\nx\r\n0\r\n\r\nEXTRA",
    b"5\r\nhel",
    b"5\r\nhello\n0\r\n\r\n",
    b"ffffffffffffffff0\r\n",
    b"0\r\nbad trailer\r\n\r\n",
    b"10\r\n" + bytes(range(16)) + b"\r\n0\r\n\r\n",
    # Review F3: the carried excess must survive a split anywhere.
    b"".join(b"1;" + b"e" * 116 + b"\r\nA\r\n" for _ in range(10)) + b"0\r\n\r\n",
    b"".join(b"1;" + b"e" * 116 + b"\r\nA\r\n" for _ in range(11)) + b"0\r\n\r\n",
    b"1\r\nA\r\n0;" + b"y" * 1039 + b"\r\n\r\n",
]
SPLIT_CASES = []
for i, data in enumerate(CHUNKED_BODIES):
    for step in (1, 2, 3, 7, 1000):
        SPLIT_CASES.append(sp(f"body {i} step {step}", data, step))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", default=DEFAULT_BINARY)
    args = ap.parse_args()
    groups = [("request heads", REQUEST_HEADS)]
    for extra in ("RESPONSE_HEADS", "REQUEST_BODIES", "RESPONSE_BODIES", "FIELD_CASES",
                  "TARGET_CASES", "WRITER_CASES", "CORS_CASES", "SPLIT_CASES"):
        if extra in globals():
            groups.append((extra.lower().replace("_", " "), globals()[extra]))
    total_agree = total_bad = 0
    status = 0
    for title, group in groups:
        cases = [(op, params, data) for _, op, params, data in group]
        names = [name for name, _, _, _ in group]
        agree, bad, code = compare(cases, names, args.binary)
        print(f"{title}: {agree} agree, {bad} disagree, harness exit {code}")
        total_agree += agree
        total_bad += bad
        status |= code
    print(f"total: {total_agree} agree, {total_bad} disagree")
    sys.exit(1 if total_bad or status else 0)


if __name__ == "__main__":
    main()
