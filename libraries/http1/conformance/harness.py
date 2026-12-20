"""Shared driver: encode records, run the native harness, compare with the reference."""

import os
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_BINARY = os.path.join(HERE, "target", "debug", "http1_conformance")

sys.path.insert(0, HERE)
import reference  # noqa: E402

OP_REQUEST = 1
OP_RESPONSE = 2
OP_REQUEST_BODY = 3
OP_RESPONSE_BODY = 4
OP_FIELDS = 5
OP_TARGET = 6
OP_WRITE = 7
OP_CORS = 8
OP_CHUNKED_SPLIT = 9


def record(op, params, data):
    p = list(params) + [0] * (4 - len(params))
    for v in p:
        assert 0 <= v < (1 << 31), v
    assert len(data) <= 65535
    return bytes([op]) + struct.pack("<IIIII", p[0], p[1], p[2], p[3], len(data)) + bytes(data)


def expected(op, params, data):
    p = list(params) + [0] * (4 - len(params))
    if op == OP_REQUEST:
        return reference.request_head(data, p[0], p[1], p[2])
    if op == OP_RESPONSE:
        return reference.response_head(data, p[0], p[1], p[2])
    if op == OP_REQUEST_BODY:
        return reference.request_message(data, p[0], p[1], p[2], p[3])
    if op == OP_RESPONSE_BODY:
        return reference.response_message(data, p[0], p[1], p[2], p[3])
    if op == OP_FIELDS:
        return reference.field_utilities(data, p[0])
    if op == OP_TARGET:
        return reference.target_utilities(data, p[0], p[1], p[2])
    if op == OP_WRITE:
        return reference.writer(data, p[0], p[1], p[2], p[3])
    if op == OP_CORS:
        return reference.cors(data, p[0])
    if op == OP_CHUNKED_SPLIT:
        return reference.chunked_split(data, p[0], p[1], p[2], p[3])
    raise ValueError(op)


def run(cases, binary=DEFAULT_BINARY, timeout=600):
    """Run (op, params, data) cases through the binary. Returns (lines, returncode)."""
    payload = b"".join(record(op, params, data) for op, params, data in cases)
    proc = subprocess.run([binary], input=payload, capture_output=True, timeout=timeout)
    lines = proc.stdout.decode("latin-1").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    return lines, proc.returncode, proc.stderr.decode("latin-1")


def compare(cases, names=None, binary=DEFAULT_BINARY, show=20):
    """Compare harness output with the reference. Returns (agree, disagree, returncode)."""
    lines, code, err = run(cases, binary)
    agree = 0
    bad = []
    for i, (op, params, data) in enumerate(cases):
        want = expected(op, params, data)
        got = lines[i] if i < len(lines) else "<missing>"
        if got == want:
            agree += 1
        else:
            bad.append((i, want, got))
    for i, want, got in bad[:show]:
        name = names[i] if names else str(i)
        op, params, data = cases[i]
        print(f"DISAGREE {name}: op={op} params={params} data={bytes(data)[:160]!r}")
        print(f"   reference: {want[:300]}")
        print(f"   makoto   : {got[:300]}")
    if code != 0:
        print(f"harness exit status {code}; stderr: {err[-2000:]}")
    return agree, len(bad), code
