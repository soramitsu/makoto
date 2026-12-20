"""Fuzz-style differential run: random and mutated inputs for every harness operation.

The native harness is a checked build: a contract or bounds fault exits with a status in
101..106. Every batch must exit 0 and every line must equal the reference.

Run: python3.12 fuzz.py [--seed N] [--cases N] [--batch N] [--binary PATH]
"""

import argparse
import random
import sys

import corpus
from harness import (
    DEFAULT_BINARY,
    OP_CHUNKED_SPLIT,
    OP_CORS,
    OP_FIELDS,
    OP_REQUEST,
    OP_REQUEST_BODY,
    OP_RESPONSE,
    OP_RESPONSE_BODY,
    OP_TARGET,
    OP_WRITE,
    expected,
    run,
)

INTERESTING = b"\r\n \t:,;=&?/%+{}\"\\0123456789abcdefABCDEF\x00\x7f\x80\xff-_.~*@[]"
WORDS = [
    b"\r\n", b"\r\n\r\n", b"\n", b"\r", b" ", b"\t", b"Content-Length: ", b"Transfer-Encoding: ",
    b"chunked", b"Host: ", b"Connection: close", b"keep-alive", b"0\r\n\r\n", b"ffffffffffffffff",
    b"18446744073709551616", b"Expect: 100-continue", b"Origin: https://wallet.niue.test",
    b"Access-Control-Request-Method: POST", b"Access-Control-Request-Headers: x-a, content-type",
    b"OPTIONS", b"HTTP/1.1", b"HTTP/1.0", b"HTTP/2.0", b"%2F", b"%00", b"%zz", b"+", b"Bearer ",
    b"application/json", b";charset=utf-8", b"\"q\\\"s\"", b"[::1]", b":65535", b":65536",
]


def mutate(rng, data, pool):
    data = bytearray(data)
    for _ in range(rng.choice([1, 1, 1, 2, 3, 4])):
        kind = rng.randrange(9)
        pos = rng.randint(0, len(data))
        if kind == 0 and data:
            i = rng.randrange(len(data))
            data[i] ^= 1 << rng.randrange(8)
        elif kind == 1:
            data[pos:pos] = bytes([rng.choice(INTERESTING)])
        elif kind == 2 and data:
            i = rng.randrange(len(data))
            del data[i:i + rng.randint(1, 4)]
        elif kind == 3:
            data[pos:pos] = rng.choice(WORDS)
        elif kind == 4 and data:
            i = rng.randrange(len(data))
            j = min(len(data), i + rng.randint(1, 16))
            data[pos:pos] = data[i:j]
        elif kind == 5:
            other = rng.choice(pool)
            if other:
                i = rng.randrange(len(other))
                data[pos:pos] = other[i:i + rng.randint(1, 24)]
        elif kind == 6 and data:
            del data[rng.randint(0, len(data)):]
        elif kind == 7 and data:
            i = rng.randrange(len(data))
            data[i] = rng.randrange(256)
        elif kind == 8 and data:
            i = rng.randrange(len(data))
            c = data[i]
            if 65 <= c <= 90 or 97 <= c <= 122:
                data[i] = c ^ 0x20
    return bytes(data[:65535])


def random_bytes(rng):
    n = rng.choice([0, 1, 2, 5, 16, 64, 200])
    if rng.random() < 0.5:
        return bytes(rng.choice(INTERESTING) for _ in range(n))
    return bytes(rng.randrange(256) for _ in range(n))


def mutate_params(rng, op, params):
    p = list(params) + [0] * (4 - len(params))
    if rng.random() < 0.2:
        if op in (OP_REQUEST, OP_RESPONSE):
            i = rng.randrange(3)
            p[i] = rng.choice([0, 1, 2, 8, 16, 33, 64, 128, 4096])
        elif op in (OP_REQUEST_BODY, OP_RESPONSE_BODY):
            i = rng.choice([0, 2, 3])
            if i == 3:
                p[3] = rng.choice([0, 1, 3, 8, 64]) | (rng.choice([0, 1, 4, 16, 4096]) << 16)
            else:
                p[i] = rng.choice([0, 1, 5, 16, 64, 1 << 20])
        elif op == OP_TARGET:
            p[rng.randrange(3)] = rng.randrange(12)
        elif op == OP_WRITE:
            i = rng.randrange(4)
            p[i] = [rng.choice([99, 100, 200, 204, 304, 404, 600, 0, 7]), rng.randrange(8),
                    rng.choice([0, 15, 30, 60, 70000]), rng.randrange(8)][i]
        elif op == OP_CORS:
            p[0] = rng.randrange(5)
        elif op == OP_CHUNKED_SPLIT:
            i = rng.randrange(4)
            p[i] = [rng.choice([1, 2, 3, 5, 64]), rng.choice([0, 1, 5, 64, 1 << 20]),
                    rng.choice([0, 1, 2, 4, 4096]), rng.choice([0, 1, 4, 4096])][i]
    return tuple(p)


def seeds():
    groups = [corpus.REQUEST_HEADS, corpus.RESPONSE_HEADS, corpus.REQUEST_BODIES,
              corpus.RESPONSE_BODIES, corpus.FIELD_CASES, corpus.TARGET_CASES,
              corpus.WRITER_CASES, corpus.CORS_CASES, corpus.SPLIT_CASES]
    out = []
    for g in groups:
        for _, op, params, data in g:
            if len(data) <= 4096:
                out.append((op, tuple(params), bytes(data)))
    return out


def generate(rng, base, n):
    pool = [d for _, _, d in base]
    cases = []
    for _ in range(n):
        op, params, data = rng.choice(base)
        if rng.random() < 0.1:
            data = random_bytes(rng)
        else:
            data = mutate(rng, data, pool)
        cases.append((op, mutate_params(rng, op, params), data))
    return cases


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--batch", type=int, default=2000)
    ap.add_argument("--binary", default=DEFAULT_BINARY)
    ap.add_argument("--show", type=int, default=10)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    base = seeds()
    totals = {}
    shown = 0
    faults = 0
    disagree = 0
    done = 0
    while done < args.cases:
        n = min(args.batch, args.cases - done)
        cases = generate(rng, base, n)
        lines, code, err = run(cases, args.binary)
        if code != 0:
            faults += 1
            print(f"FAULT: harness exit status {code} after {len(lines)} of {n} lines")
            if len(lines) < n:
                op, params, data = cases[len(lines)]
                print(f"   first unanswered case: op={op} params={params} data={data[:200]!r}")
            print(f"   stderr: {err[-1000:]}")
        for i, (op, params, data) in enumerate(cases):
            want = expected(op, params, data)
            got = lines[i] if i < len(lines) else "<missing>"
            a, b = totals.get(op, (0, 0))
            if got == want:
                totals[op] = (a + 1, b)
            else:
                totals[op] = (a, b + 1)
                disagree += 1
                if shown < args.show:
                    shown += 1
                    print(f"DISAGREE op={op} params={params} data={data[:200]!r}")
                    print(f"   reference: {want[:300]}")
                    print(f"   makoto   : {got[:300]}")
        done += n
    names = {OP_REQUEST: "request heads", OP_RESPONSE: "response heads",
             OP_REQUEST_BODY: "request messages", OP_RESPONSE_BODY: "response messages",
             OP_FIELDS: "field values", OP_TARGET: "targets", OP_WRITE: "writer",
             OP_CORS: "cors", OP_CHUNKED_SPLIT: "chunked split"}
    for op in sorted(totals):
        a, b = totals[op]
        print(f"{names[op]}: {a} agree, {b} disagree")
    print(f"fuzz seed {args.seed}: {done} cases, {disagree} disagree, {faults} faulting batches")
    sys.exit(1 if disagree or faults else 0)


if __name__ == "__main__":
    main()
