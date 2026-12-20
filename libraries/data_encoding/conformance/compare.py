#!/usr/bin/env python3.12
"""Differential check of libraries/data_encoding (base32) against Python 3.12.

Builds nothing: run `kamotsu --package libraries/data_encoding/conformance build`
first. Usage: compare.py [--binary PATH] [--quick] [--seed N]

Every record goes to the Makoto harness (records `[mode][len][bytes]`) and to
two references:

  * `model_*`: a line-by-line transcription of data-encoding 2.11.1's BASE32 /
    BASE32_NOPAD decoder (`decode_base_mut`, `decode_pad_mut`, `check_pad`,
    `check_trail`). The harness must agree with it exactly: result, decoded
    bytes, error kind and error position.
  * Python's `base64.b32encode` / `b32decode`. Encodings must be identical.
    Accept/reject must agree except for the deliberate differences counted
    below (Python is not data-encoding):
      - trailing: Python ignores non-zero unused bits in the last symbol;
        data-encoding (and this library) refuse them (`Trailing`);
      - concatenated: data-encoding accepts several padded blocks in one
        input (`MY======MY======`); Python refuses `=` before the end;
      - nopad-equals: for BASE32_NOPAD the Python reference pads the input
        with `=` to a multiple of 8, so an input that already carries `=`
        is refused here by rule (data-encoding has no padding character
        in BASE32_NOPAD and refuses it as a symbol).
    Where both accept, the decoded bytes must be identical.
"""
import argparse
import base64
import binascii
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_BINARY = os.path.join(HERE, "target", "debug", "data_encoding_vectors")
ALPHABET = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"
VALUES = {c: i for i, c in enumerate(ALPHABET)}


def bits_to_bytes(symbols):
    """Decode a run of symbols (no padding), msb first, dropping unused bits."""
    acc = 0
    nbits = 0
    out = bytearray()
    for c in symbols:
        acc = (acc << 5) | VALUES[c]
        nbits += 5
        if nbits >= 8:
            nbits -= 8
            out.append((acc >> nbits) & 0xFF)
    return bytes(out)


def trailing_ok(symbols):
    trail = 5 * len(symbols) % 8
    if trail == 0:
        return True
    mask = (1 << trail) - 1
    return VALUES[symbols[-1]] & mask == 0


def base_decode(s):
    """decode_base_mut over a whole input whose length is valid."""
    for i, c in enumerate(s):
        if c not in VALUES:
            return ("err", "S", i)
    if not trailing_ok(s):
        return ("err", "T", len(s) - 1)
    return ("ok", bits_to_bytes(s))


def model_nopad(s):
    n = len(s)
    if n % 8 in (1, 3, 6):
        return ("err", "L", n - 1)
    return base_decode(s)


def model_pad(s):
    n = len(s)
    if n % 8:
        return ("err", "L", n - n % 8)
    out = bytearray()
    inpos = 0
    while inpos < n:
        rest = s[inpos:]
        bad = next((i for i, c in enumerate(rest) if c not in VALUES), None)
        if bad is None:
            out += bits_to_bytes(rest)
            break
        read = bad // 8 * 8
        out += bits_to_bytes(rest[:read])
        inpos += read
        block = s[inpos:inpos + 8]
        count = len(block) - len(block.rstrip(b"="))
        length = 8 - count
        if not (length > 0 and 5 * length % 8 < 5):
            return ("err", "P", inpos + length)
        r = base_decode(block[:length])
        if r[0] == "err":
            return ("err", r[1], inpos + r[2])
        out += r[1]
        inpos += 8
    return ("ok", bytes(out))


def python_decode(s, pad):
    """Python's b32decode, or None when it refuses."""
    if not pad:
        if b"=" in s:
            return None
        if len(s) % 8:
            s = s + b"=" * (8 - len(s) % 8)
    try:
        return base64.b32decode(s)
    except (binascii.Error, ValueError):
        return None


def render(r):
    if r[0] == "ok":
        return "ok %d %s" % (len(r[1]), "".join("%d," % b for b in r[1]))
    return "err %s %d" % (r[1], r[2])


def expected_encode(data):
    padded = base64.b32encode(data)
    plain = padded.rstrip(b"=")
    return "E ok %d %s | ok %d %s" % (len(padded), padded.decode(), len(plain), plain.decode())


def expected_decode(text):
    return "D %s | %s" % (render(model_nopad(text)), render(model_pad(text)))


def mutate(rng, s):
    s = bytearray(s)
    kind = rng.randrange(10)
    if kind == 0 and s:
        s[rng.randrange(len(s))] = rng.randrange(256)
    elif kind == 1 and s:
        i = rng.randrange(len(s))
        s[i] = s[i] | 0x20  # lowercase letters, digits unchanged
    elif kind == 2 and s:
        s[rng.randrange(len(s))] = ord("=")
    elif kind == 3:
        s.insert(rng.randrange(len(s) + 1), rng.choice(ALPHABET + b"=01890a"))
    elif kind == 4 and s:
        del s[rng.randrange(len(s))]
    elif kind == 5 and s:
        del s[rng.randrange(len(s)):]
    elif kind == 6:
        s += b"=" * rng.randrange(1, 9)
    elif kind == 7 and s:
        # change the last symbol to set unused bits
        stripped = bytes(s).rstrip(b"=")
        if stripped:
            i = len(stripped) - 1
            s[i] = ALPHABET[(VALUES.get(s[i], 0) | 1) % 32]
    elif kind == 8:
        s = bytearray(rng.choice(ALPHABET + b"=") for _ in range(rng.randrange(0, 40)))
    else:
        s = s.rstrip(b"=")
    return bytes(s[:255])


def corpus(rng, quick):
    enc = []
    dec = []
    n_random = 3000 if quick else 20000
    for n in range(0, 256):
        enc.append(bytes(rng.randrange(256) for _ in range(n)))
    for _ in range(n_random):
        n = rng.choice([rng.randrange(0, 16), rng.randrange(0, 64), rng.randrange(0, 156)])
        data = bytes(rng.randrange(256) for _ in range(n))
        enc.append(data)
        padded = base64.b32encode(data)
        plain = padded.rstrip(b"=")
        for t in (padded, plain):
            if len(t) <= 255:
                dec.append(t)
                dec.append(mutate(rng, t))
                dec.append(mutate(rng, mutate(rng, t)))
    # concatenated padded blocks and edge shapes
    for _ in range(n_random // 10):
        parts = [base64.b32encode(bytes(rng.randrange(256) for _ in range(rng.randrange(0, 12))))
                 for _ in range(rng.randrange(1, 5))]
        t = b"".join(parts)
        if len(t) <= 255:
            dec.append(t)
            dec.append(mutate(rng, t))
    for pads in range(0, 9):
        for syms in range(0, 9 - pads):
            dec.append(b"A" * syms + b"=" * pads)
            dec.append(b"7" * syms + b"=" * pads)
    for b in range(256):
        dec.append(bytes([b]) * 2)
        dec.append(b"MY" + bytes([b]) + b"=====")
    return enc, dec


def run(binary, enc, dec):
    payload = bytearray()
    for d in enc:
        payload += bytes([0, len(d)]) + d
    for t in dec:
        payload += bytes([1, len(t)]) + t
    out = subprocess.run([binary], input=bytes(payload), capture_output=True, check=False)
    lines = out.stdout.decode("latin-1").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    if out.returncode != 0 or len(lines) != len(enc) + len(dec):
        sys.exit("harness failed: exit %d, %d lines for %d records\n%s" % (
            out.returncode, len(lines), len(enc) + len(dec), out.stderr.decode(errors="replace")[:2000]))
    return lines


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", default=DEFAULT_BINARY)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    enc, dec = corpus(rng, args.quick)
    lines = run(args.binary, enc, dec)
    failures = 0
    diffs = {"trailing": 0, "concatenated": 0, "nopad-equals": 0}
    accept = {"nopad": [0, 0], "pad": [0, 0]}
    for d, line in zip(enc, lines[:len(enc)]):
        want = expected_encode(d)
        if line != want:
            failures += 1
            if failures <= 10:
                print("ENCODE MISMATCH %r\n  got  %s\n  want %s" % (d, line, want))
    for t, line in zip(dec, lines[len(enc):]):
        want = expected_decode(t)
        if line != want:
            failures += 1
            if failures <= 10:
                print("DECODE MISMATCH %r\n  got  %s\n  want %s" % (t, line, want))
            continue
        for pad, model in ((False, model_nopad), (True, model_pad)):
            m = model(t)
            p = python_decode(t, pad)
            key = "pad" if pad else "nopad"
            accept[key][0 if m[0] == "ok" else 1] += 1
            if m[0] == "ok" and p is not None:
                if m[1] != p:
                    failures += 1
                    print("BYTES DIFFER from Python %r pad=%s" % (t, pad))
            elif m[0] == "ok" and p is None:
                if pad and b"=" in t.rstrip(b"="):
                    diffs["concatenated"] += 1
                else:
                    failures += 1
                    print("ACCEPTED, Python refuses %r pad=%s" % (t, pad))
            elif m[0] == "err" and p is not None:
                if m[1] == "T":
                    diffs["trailing"] += 1
                else:
                    failures += 1
                    print("REFUSED (%s), Python accepts %r pad=%s" % (render(m), t, pad))
    # nopad inputs carrying '=' that b32decode itself would accept
    for t in dec:
        if b"=" in t and len(t) % 8 == 0:
            try:
                base64.b32decode(t)
                diffs["nopad-equals"] += 1
            except (binascii.Error, ValueError):
                pass
    print("encode records: %d, decode records: %d" % (len(enc), len(dec)))
    print("nopad accepted/refused: %d/%d, padded accepted/refused: %d/%d" % (
        accept["nopad"][0], accept["nopad"][1], accept["pad"][0], accept["pad"][1]))
    print("deliberate differences from Python: %s" % diffs)
    print("failures: %d" % failures)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
