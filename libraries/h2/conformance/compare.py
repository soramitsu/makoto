"""Differential conformance of the Makoto h2 library against conformance/h2ref.py.

Usage:
  K=/path/to/kamotsu
  $K --package conformance/harness build
  python3.12 -B conformance/compare.py [--seed N] [--rounds N] [--bin PATH]

Runs RFC 7541 Appendix C, randomized header lists through both directions of HPACK,
malformed blocks, Huffman strings and frame headers, and prints counts per category.
Exit status 1 on any disagreement.
"""

import argparse
import os
import random
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import h2ref  # noqa: E402
import rfc_vectors  # noqa: E402

DEFAULT_BIN = HERE / "harness" / "target" / "debug" / "h2_conformance"
MAX_LIST = 16384


def command(op, payload):
    return op.encode() + struct.pack(">I", len(payload)) + payload


def field_list(fields):
    out = bytearray()
    for n, v in fields:
        out += struct.pack(">HH", len(n), len(v)) + n + v
    return bytes(out)


def parse_fields(tokens):
    out = []
    for tok in tokens:
        if tok == "?":
            out.append(("?", "?"))
            continue
        n, v = tok.split("=")
        out.append((bytes.fromhex(n), bytes.fromhex(v)))
    return out


def run(binary, commands):
    data = b"".join(commands)
    proc = subprocess.run([str(binary)], input=data, capture_output=True, timeout=600)
    lines = proc.stdout.decode().splitlines()
    if proc.returncode != 0:
        raise SystemExit("harness exited %d: %s" % (proc.returncode, proc.stderr.decode()[-2000:]))
    return lines


def parse_decode_line(line):
    # D status size fields... | entries...
    head, _, entries = line.partition(" |")
    parts = head.split()
    assert parts[0] == "D", line
    status = int(parts[1])
    size = int(parts[2])
    return status, size, parse_fields(parts[3:]), parse_fields(entries.split())


class Report:
    def __init__(self):
        self.counts = {}
        self.failures = []

    def ok(self, cat):
        self.counts.setdefault(cat, [0, 0])[0] += 1

    def bad(self, cat, msg):
        self.counts.setdefault(cat, [0, 0])[1] += 1
        if len(self.failures) < 30:
            self.failures.append("%s: %s" % (cat, msg))

    def check(self, cat, cond, msg):
        (self.ok if cond else lambda c: self.bad(c, msg))(cat)


# ---------------------------------------------------------------------------------------
# Generators

NAME_POOL = [n for n, _ in h2ref.STATIC_TABLE] + [
    b"grpc-status", b"grpc-message", b"content-type", b"te", b"x-request-id", b"grpc-encoding",
    b"x-niue-trace", b"authorization", b"user-agent",
]
VALUE_POOL = [v for _, v in h2ref.STATIC_TABLE if v] + [
    b"application/grpc", b"trailers", b"0", b"13", b"gzip", b"identity",
]


def rand_bytes(rng, lo, hi, alphabet=None):
    n = rng.randint(lo, hi)
    if alphabet is None:
        return bytes(rng.randrange(256) for _ in range(n))
    return bytes(rng.choice(alphabet) for _ in range(n))


TOKEN = b"abcdefghijklmnopqrstuvwxyz0123456789-_.:"


def rand_field(rng):
    r = rng.random()
    if r < 0.4:
        name = rng.choice(NAME_POOL)
    else:
        name = rand_bytes(rng, 1, 24, TOKEN)
    r = rng.random()
    if r < 0.3:
        value = rng.choice(VALUE_POOL)
    elif r < 0.8:
        value = rand_bytes(rng, 0, 40, bytes(range(32, 127)))
    elif r < 0.95:
        value = rand_bytes(rng, 0, 40)
    else:
        value = rand_bytes(rng, 100, 1500, bytes(range(32, 127)))
    return name, value


def rand_list(rng, max_fields=12):
    return [rand_field(rng) for _ in range(rng.randint(1, max_fields))]


def chooser(rng):
    def choose(has_full):
        if has_full is None:
            return rng.random() < 0.5
        kinds = ["incremental", "without", "never"]
        if has_full:
            kinds += ["indexed", "indexed"]
        return rng.choice(kinds)
    return choose


# ---------------------------------------------------------------------------------------
# Checks

def rfc_vectors_check(binary, rep):
    cmds = []
    expect = []
    for name, limit, seq in rfc_vectors.SEQUENCES:
        cmds.append(command("T", struct.pack(">H", limit)))
        expect.append(None)
        for i, (block, fields, table, size) in enumerate(seq):
            cmds.append(command("D", block))
            expect.append((name + "/%d" % (i + 1), fields, table, size))
    lines = run(binary, cmds)
    for line, exp in zip(lines, expect):
        if exp is None:
            continue
        status, size, fields, table = parse_decode_line(line)
        tag, efields, etable, esize = exp
        rep.check("rfc7541-C", status == 0 and fields == efields and table == etable
                  and size == esize, "%s got %r" % (tag, line[:300]))


def random_decode_check(binary, rep, rng, rounds):
    cmds = []
    expect = []
    for r in range(rounds):
        limit = rng.choice([4096, 4096, 256, 1024, 0, 100])
        enc = h2ref.Encoder(limit, rng)
        dec = h2ref.Decoder(limit, MAX_LIST)
        cmds.append(command("T", struct.pack(">H", limit)))
        expect.append(None)
        for b in range(rng.randint(1, 6)):
            fields = rand_list(rng)
            prefix = b""
            if rng.random() < 0.15:
                prefix = enc.size_update(rng.randint(0, limit))
                if rng.random() < 0.3:
                    prefix += enc.size_update(rng.randint(0, limit))
            block = prefix + enc.encode(fields, chooser(rng))
            try:
                want = ("ok", dec.decode(block), list(dec.table.entries), dec.table.size)
            except h2ref.HpackError:
                want = ("err",)
                dec = h2ref.Decoder(limit, MAX_LIST)
            cmds.append(command("D", block))
            expect.append((fields, want))
            if want[0] == "err":
                break
    lines = run(binary, cmds)
    for line, exp in zip(lines, expect):
        if exp is None:
            continue
        fields, want = exp
        status, size, got, table = parse_decode_line(line)
        if want[0] == "ok":
            rep.check("hpack-decode-random", status == 0 and got == want[1] and table == want[2]
                      and size == want[3], "want %r got %r" % (want[1][:3], line[:200]))
        else:
            rep.check("hpack-decode-random-rejected", status != 0, line[:200])


def mutate(rng, block):
    b = bytearray(block)
    r = rng.random()
    if r < 0.25 and b:
        del b[rng.randrange(len(b)):]
    elif r < 0.5 and b:
        i = rng.randrange(len(b))
        b[i] ^= 1 << rng.randrange(8)
    elif r < 0.7:
        b[rng.randrange(len(b) + 1):rng.randrange(len(b) + 1)] = rand_bytes(rng, 1, 4)
    elif r < 0.85:
        return rand_bytes(rng, 1, 40)
    else:
        # Huffman strings with bad padding or EOS
        tail = rng.choice([b"\xff\xff\xff\xff", b"\x00", b"\xfe", b"\xff\xff"])
        return bytes([0x00, 0x80 | len(tail) + 1, 0x1f]) + tail[: len(tail)] + b"\x01a"
    return bytes(b)


def malformed_check(binary, rep, rng, rounds):
    cmds = []
    expect = []
    for r in range(rounds):
        limit = 4096
        enc = h2ref.Encoder(limit, rng)
        fields = rand_list(rng)
        block = mutate(rng, enc.encode(fields, chooser(rng)))
        dec = h2ref.Decoder(limit, MAX_LIST)
        try:
            want = ("ok", dec.decode(block), list(dec.table.entries), dec.table.size)
        except h2ref.HpackError:
            want = ("err",)
        cmds.append(command("T", struct.pack(">H", limit)))
        expect.append(None)
        cmds.append(command("D", block))
        expect.append((block, want))
    lines = run(binary, cmds)
    for line, exp in zip(lines, expect):
        if exp is None:
            continue
        block, want = exp
        status, size, got, table = parse_decode_line(line)
        if want[0] == "ok":
            rep.check("hpack-malformed-accepted", status == 0 and got == want[1]
                      and table == want[2] and size == want[3],
                      "%s want ok got %s" % (block.hex(), line[:200]))
        else:
            rep.check("hpack-malformed-rejected", status != 0,
                      "%s want reject got %s" % (block.hex(), line[:200]))


def encode_check(binary, rep, rng, rounds):
    cmds = []
    expect = []
    for r in range(rounds):
        fields = rand_list(rng)
        flags = rng.randrange(4)
        cmds.append(command("E", bytes([flags]) + field_list(fields)))
        expect.append((fields, flags))
    lines = run(binary, cmds)
    for line, (fields, flags) in zip(lines, expect):
        parts = line.split()
        n = int(parts[1])
        block = bytes.fromhex(parts[2]) if len(parts) > 2 else b""
        dec = h2ref.Decoder(4096, 1 << 30)
        try:
            got = dec.decode(block)
            fine = got == fields and dec.table.entries == [] and n == len(block)
            if flags & 2:
                fine = fine and block[:1] == b"\x20"
        except h2ref.HpackError as e:
            fine = False
            got = str(e)
        rep.check("hpack-encode-roundtrip", fine, "%r -> %r" % (fields[:2], got))
        # Huffman-coded strings must be used only where shorter; with flags & 1 unset none.
        if not flags & 1:
            rep.check("hpack-encode-no-huffman", not huffman_used(block), block.hex())


def huffman_used(block):
    """Whether any string literal in a block produced by the simple encoder is Huffman coded."""
    pos = 0
    while pos < len(block):
        b = block[pos]
        if b >= 128:
            _, pos = h2ref.decode_int(block, pos, 7)
            continue
        if 32 <= b < 64:
            _, pos = h2ref.decode_int(block, pos, 5)
            continue
        prefix = 6 if b >= 64 else 4
        idx, pos = h2ref.decode_int(block, pos, prefix)
        for _ in range(1 if idx else 2):
            if block[pos] >= 128:
                return True
            n, pos = h2ref.decode_int(block, pos, 7)
            pos += n
    return False


def huffman_check(binary, rep, rng, rounds):
    cmds = []
    expect = []
    for r in range(rounds):
        s = rand_bytes(rng, 0, 64) if rng.random() < 0.5 else rand_bytes(rng, 0, 64, TOKEN)
        cmds.append(command("h", s))
        expect.append(("enc", s))
        if rng.random() < 0.5:
            junk = rand_bytes(rng, 0, 12)
        else:
            junk = h2ref.huffman_encode(s)
            if junk and rng.random() < 0.5:
                junk = mutate_bits(rng, junk)
        cmds.append(command("H", junk))
        expect.append(("dec", junk))
    lines = run(binary, cmds)
    for line, (kind, data) in zip(lines, expect):
        parts = line.split()
        if kind == "enc":
            want = h2ref.huffman_encode(data)
            got = bytes.fromhex(parts[2]) if len(parts) > 2 else b""
            exp_len = len(want) if (data and len(data) <= 1 << 24) else 0
            rep.check("huffman-encode", got == want and int(parts[1]) == exp_len,
                      "%s want %s got %s" % (data.hex(), want.hex(), line))
        else:
            try:
                want = h2ref.huffman_decode(data)
                ok = parts[1] == "1" and bytes.fromhex(parts[2] if len(parts) > 2 else "") == want
                rep.check("huffman-decode-valid", ok, "%s got %s" % (data.hex(), line))
            except h2ref.HpackError:
                rep.check("huffman-decode-invalid", parts[1] == "0",
                          "%s got %s" % (data.hex(), line))


def mutate_bits(rng, data):
    b = bytearray(data)
    i = rng.randrange(len(b))
    b[i] ^= 1 << rng.randrange(8)
    return bytes(b)


def ref_body(kind, flags, payload):
    """RFC 9113 §6.1 and §6.2: (ok, pad-length-prefix, trailing padding, dependency) or code."""
    pos = 0
    pad = 0
    dep = 0
    if flags & 8:
        if not payload:
            return ("err", 1 if kind == 0 else 6)
        pad = payload[0]
        pos = 1
    if kind == 1 and flags & 0x20:
        if len(payload) - pos < 5:
            return ("err", 6)
        dep = int.from_bytes(payload[pos:pos + 4], "big") & 0x7FFFFFFF
        pos += 5
    if pad > len(payload) - pos:
        return ("err", 1)
    return ("ok", pos, pad, dep)


def frame_check(binary, rep, rng, rounds):
    cmds = []
    expect = []
    for r in range(rounds):
        data = bytearray()
        for _ in range(rng.randint(0, 5)):
            kind = rng.choice([0, 1, 1, 2, 3, 4, 6, 7, 8, 9, 0xFA])
            flags = rng.randrange(256)
            payload = rand_bytes(rng, 0, 40)
            stream = rng.randrange(1 << 32)
            data += h2ref.frame(kind, flags, stream, payload)[:5] + stream.to_bytes(4, "big") + payload
        if rng.random() < 0.3:
            data += rand_bytes(rng, 0, 12)
        cmds.append(command("F", bytes(data)))
        expect.append(bytes(data))
    lines = run(binary, cmds)
    for line, data in zip(lines, expect):
        frames, rest = h2ref.read_frames(data)
        want = "F"
        for n, kind, flags, stream, payload in frames:
            item = " [%d %d %d %d" % (n, kind, flags, stream)
            if kind in (0, 1):
                b = ref_body(kind, flags, payload)
                if b[0] == "ok":
                    item += " ok %d %d %d" % (b[1], b[2], b[3])
                else:
                    item += " err %d" % b[1]
            want += item + "]"
        if rest:
            want += (" rest %d" % len(rest)) if len(rest) < 9 else (" partial %d" % len(rest))
        rep.check("frame-parse", line == want, "\nwant %s\ngot  %s" % (want, line))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--rounds", type=int, default=300)
    ap.add_argument("--bin", default=os.environ.get("H2_HARNESS", str(DEFAULT_BIN)))
    args = ap.parse_args()
    binary = Path(args.bin)
    rng = random.Random(args.seed)
    assert h2ref.check_table()
    rep = Report()
    rfc_vectors_check(binary, rep)
    random_decode_check(binary, rep, rng, args.rounds)
    malformed_check(binary, rep, rng, args.rounds * 3)
    encode_check(binary, rep, rng, args.rounds)
    huffman_check(binary, rep, rng, args.rounds * 2)
    frame_check(binary, rep, rng, args.rounds)
    total_bad = 0
    for cat in sorted(rep.counts):
        good, bad = rep.counts[cat]
        total_bad += bad
        print("%-32s %6d agree %4d disagree" % (cat, good, bad))
    for f in rep.failures:
        print("FAIL", f)
    sys.exit(1 if total_bad else 0)


if __name__ == "__main__":
    main()
