#!/usr/bin/env python3.12
"""Differential check of libraries/uuid against Python 3.12's uuid module.

Builds nothing: run `kamotsu --package libraries/uuid/conformance build` first.
Usage: compare.py [--binary PATH] [--quick] [--seed N]

Text records go to the Makoto harness and to `model_parse`, a transcription of
the uuid crate's `try_parse` (1.29.0: 32 simple digits, 36 hyphenated, 38
braced, 45 with a `urn:uuid:` prefix of any case; 1.26.0: the prefix in
lowercase only; hex digits of either case everywhere). The harness must agree
with the model exactly. The model is then compared with `uuid.UUID(text)`:
whatever the model accepts Python must accept with the same value, except

  * urn-case: a `urn:uuid:` prefix that is not all lowercase (Python strips
    only the lowercase spelling);

and whatever Python accepts beyond the model is a deliberate difference
(python-lenient: hyphens anywhere, partial prefixes, unbalanced braces,
underscores, a `+` sign or surrounding whitespace that `int(_, 16)` takes).

`parse_canonical` / `is_canonical_v4` are checked against the lowercase
hyphenated spelling (`str(uuid.UUID(...))`) and against niue-makoto/workload's
`uuid_text` rule (version nibble 4 at byte 14, no variant restriction).

Byte records check formatting, version, variant, nil, the (hi, lo) split and
`from_random_bytes` against `uuid.UUID(bytes=..., version=4)`.
"""
import argparse
import os
import random
import subprocess
import sys
import uuid

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_BINARY = os.path.join(HERE, "target", "debug", "uuid_vectors")
HEX = set(b"0123456789abcdefABCDEF")
LOWER = set(b"0123456789abcdef")
HYPHENS = (8, 13, 18, 23)


def hyphenated(s, digits=HEX):
    if len(s) != 36 or any(s[i] != 0x2D for i in HYPHENS):
        return None
    body = bytes(c for i, c in enumerate(s) if i not in HYPHENS)
    if any(c not in digits for c in body):
        return None
    return bytes.fromhex(body.decode())


def model_parse(s, v126=False):
    n = len(s)
    if n == 32:
        return bytes.fromhex(s.decode()) if all(c in HEX for c in s) else None
    if n == 36:
        return hyphenated(s)
    if n == 38 and s[0] == 0x7B and s[-1] == 0x7D:
        return hyphenated(s[1:37])
    if n == 45:
        prefix = s[:9]
        if prefix == b"urn:uuid:" or (not v126 and prefix.lower() == b"urn:uuid:"):
            return hyphenated(s[9:])
    return None


def model_canonical(s):
    return hyphenated(s, LOWER)


def workload_uuid_text(s):
    return model_canonical(s) is not None and s[14] == 0x34


def python_parse(s):
    try:
        text = s.decode("ascii")
    except UnicodeDecodeError:
        return None
    try:
        return uuid.UUID(text).bytes
    except ValueError:
        return None


def show(b):
    return "0" if b is None else "1:" + b.hex()


def expected_text(s):
    p = model_parse(s)
    c = model_canonical(s)
    v4 = c is not None and s[14] == 0x34
    return "T %s %s %s %d %s %s" % (show(p), show(model_parse(s, True)), show(c), int(v4), show(p), show(c))


def expected_bytes(r):
    u = uuid.UUID(bytes=r)
    n = u.int
    top = r[8]
    variant = 0 if top & 0x80 == 0 else 1 if top & 0xC0 == 0x80 else 2 if top & 0xE0 == 0xC0 else 3
    v4 = uuid.UUID(bytes=r, version=4)
    return "R %s %s %d %d %d %d %d %s %s" % (
        str(u), u.hex, (n >> 76) & 0xF, variant, int(n == 0), n >> 64, n & ((1 << 64) - 1),
        u.hex, str(v4))


def mutate(rng, s):
    s = bytearray(s)
    kind = rng.randrange(9)
    if kind == 0 and s:
        s[rng.randrange(len(s))] = rng.randrange(256)
    elif kind == 1 and s:
        i = rng.randrange(len(s))
        s[i] = ord(chr(s[i]).swapcase()) if chr(s[i]).isalpha() else s[i]
    elif kind == 2 and s:
        s[rng.randrange(len(s))] = ord("-")
    elif kind == 3:
        s.insert(rng.randrange(len(s) + 1), rng.choice(b"-{}_+ gG0aA:"))
    elif kind == 4 and s:
        del s[rng.randrange(len(s))]
    elif kind == 5:
        s = bytearray(b"{") + s + bytearray(b"}")
    elif kind == 6:
        s = bytearray(rng.choice([b"urn:uuid:", b"URN:UUID:", b"Urn:Uuid:", b"urn:", b"uuid:", b"urn:uuid"])) + s
    elif kind == 7:
        s = s.replace(b"-", b"")
    else:
        s = bytearray(c for c in s if c != 0x2D)
        for i in sorted(rng.sample(range(len(s) + 1), k=min(4, len(s) + 1))):
            s.insert(i, 0x2D)
    return bytes(s[:255])


def corpus(rng, quick):
    texts = []
    raws = []
    n = 3000 if quick else 25000
    for _ in range(n):
        r = bytes(rng.randrange(256) for _ in range(16))
        raws.append(r)
        u = uuid.UUID(bytes=r)
        forms = [str(u).encode(), u.hex.encode(), str(u).upper().encode(), b"{" + str(u).encode() + b"}",
                 u.urn.encode(), u.urn.upper().encode(), b"URN:uuid:" + str(u).encode(),
                 str(uuid.UUID(bytes=r, version=4)).encode()]
        for f in forms:
            texts.append(f)
        texts.append(mutate(rng, rng.choice(forms)))
        texts.append(mutate(rng, mutate(rng, rng.choice(forms))))
    raws += [bytes(16), b"\xff" * 16, bytes(6) + b"\x40" + bytes(9), bytes(8) + b"\x80" + bytes(7),
             bytes(8) + b"\xc0" + bytes(7), bytes(8) + b"\xe0" + bytes(7)]
    texts += [b"", b"-", b"{}", b"urn:uuid:", b"00000000-0000-0000-0000-000000000000",
              b"00000000000000000000000000000000", b"{00000000-0000-4000-8000-000000000000}",
              b"00000000-0000-4000-8000-00000000000g", b" 0000000-0000-4000-8000-000000000000"]
    for length in range(0, 50):
        texts.append(bytes(rng.choice(b"0123456789abcdefABCDEF-{}:nru") for _ in range(length)))
    return texts, raws


def run(binary, texts, raws):
    payload = bytearray()
    for t in texts:
        payload += bytes([0, len(t)]) + t
    for r in raws:
        payload += bytes([1, 16]) + r
    out = subprocess.run([binary], input=bytes(payload), capture_output=True, check=False)
    lines = out.stdout.decode("latin-1").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    if out.returncode != 0 or len(lines) != len(texts) + len(raws):
        sys.exit("harness failed: exit %d, %d lines for %d records\n%s" % (
            out.returncode, len(lines), len(texts) + len(raws), out.stderr.decode(errors="replace")[:2000]))
    return lines


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", default=DEFAULT_BINARY)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    texts, raws = corpus(rng, args.quick)
    lines = run(args.binary, texts, raws)
    failures = 0
    diffs = {"urn-case": 0, "python-lenient": 0}
    accepted = refused = canonical = 0
    for t, line in zip(texts, lines[:len(texts)]):
        want = expected_text(t)
        if line != want:
            failures += 1
            if failures <= 10:
                print("TEXT MISMATCH %r\n  got  %s\n  want %s" % (t, line, want))
            continue
        m = model_parse(t)
        p = python_parse(t)
        c = model_canonical(t)
        if m is not None:
            accepted += 1
            if p is None:
                if len(t) == 45 and t[:9] != b"urn:uuid:":
                    diffs["urn-case"] += 1
                else:
                    failures += 1
                    print("ACCEPTED, Python refuses %r" % t)
            elif p != m:
                failures += 1
                print("VALUE DIFFERS from Python %r" % t)
        else:
            refused += 1
            if p is not None:
                diffs["python-lenient"] += 1
        if c is not None:
            canonical += 1
            if p is None or str(uuid.UUID(bytes=p)).encode() != t:
                failures += 1
                print("CANONICAL but not Python's spelling %r" % t)
        elif p is not None and str(uuid.UUID(bytes=p)).encode() == t:
            failures += 1
            print("Python's spelling refused as canonical %r" % t)
        v4_line = line.split(" ")[4]
        if v4_line != str(int(workload_uuid_text(t))):
            failures += 1
            print("is_canonical_v4 disagrees with workload uuid_text %r" % t)
    for r, line in zip(raws, lines[len(texts):]):
        want = expected_bytes(r)
        if line != want:
            failures += 1
            if failures <= 20:
                print("BYTES MISMATCH %s\n  got  %s\n  want %s" % (r.hex(), line, want))
    print("text records: %d (accepted %d, refused %d, canonical %d), byte records: %d" % (
        len(texts), accepted, refused, canonical, len(raws)))
    print("deliberate differences from Python: %s" % diffs)
    print("failures: %d" % failures)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
