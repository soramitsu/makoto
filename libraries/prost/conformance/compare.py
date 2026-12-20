"""Compare the Makoto `prost` runtime (checked native build) with independent references.

1. pbref.py, a standard-library proto3 codec written for this harness, decides every
   varint, field, packed run, UTF-8 and zigzag case; the driver's status, values and
   positions must match it exactly. pbref's varint reader is itself cross-checked
   against a literal transcription of prost 0.14's `decode_varint_slow`.
2. protoc --decode_raw (the C++ protobuf parser) is an oracle for acceptance: whatever
   the driver accepts as a field sequence must parse, and truncations and length
   overruns it refuses must fail there too. Encoder output must parse to the same
   field numbers and varint values.

Run from anywhere: python3.12 -B compare.py --kamotsu PATH [--quick] [--seed N]
"""
import argparse
import concurrent.futures
import random
import re
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import pbref  # noqa: E402

ERRORS = ["Truncated", "VarintOverflow", "NonCanonical", "InvalidKey", "FieldNumber", "WireType",
          "LengthOverrun", "Utf8", "Duplicate", "UnknownField", "Missing", "Limit"]


def code_of(kind):
    return ERRORS.index(kind) + 1


def record(op, flag, payload):
    return bytes([op, flag]) + struct.pack(">I", len(payload)) + payload


def run_driver(binary, recs):
    data = b"".join(record(*r) for r in recs) + b"\x00"
    out = subprocess.run([binary], input=data, capture_output=True, check=True).stdout
    results, at = [], 0
    while at < len(out):
        status = out[at]
        n = struct.unpack(">I", out[at + 1:at + 5])[0]
        results.append((status, out[at + 5:at + 5 + n]))
        at += 5 + n
    if len(results) != len(recs):
        raise SystemExit(f"driver returned {len(results)} results for {len(recs)} records")
    return results


def protoc_accepts(data):
    r = subprocess.run(["protoc", "--decode_raw"], input=data, capture_output=True)
    return r.returncode == 0, r.stdout.decode("utf-8", "replace")


def protoc_many(inputs):
    with concurrent.futures.ThreadPoolExecutor(max_workers=24) as pool:
        return list(pool.map(protoc_accepts, inputs))


# Expected driver outputs --------------------------------------------------------------

def exp_read_varint(p, canonical):
    try:
        v, nxt = pbref.read_varint(p, 0, len(p), canonical)
        return 0, struct.pack(">QI", v, nxt)
    except pbref.WireError as e:
        return code_of(e.kind), b""


def exp_read_fields(p, canonical):
    out = b""
    pos = 0
    while pos < len(p):
        try:
            number, wt, value, start, stop, nxt = pbref.read_field(p, pos, len(p), canonical)
        except pbref.WireError as e:
            return code_of(e.kind), out + struct.pack(">I", pos)
        out += struct.pack(">IBQII", number, wt, value, start, stop)
        pos = nxt
    return 0, out


def exp_count(fn, *args):
    try:
        return 0, struct.pack(">I", fn(*args))
    except pbref.WireError as e:
        return code_of(e.kind), b""


def exp_count_fields(p, canonical, limit=64):
    pos, n = 0, 0
    while pos < len(p):
        if n == limit:
            return code_of("Limit"), b""
        try:
            pos = pbref.read_field(p, pos, len(p), canonical)[5]
        except pbref.WireError as e:
            return code_of(e.kind), b""
        n += 1
    return 0, struct.pack(">I", n)


# Generators ---------------------------------------------------------------------------

def rand_u64(rng):
    bits = rng.choice([0, 1, 7, 8, 14, 15, 21, 28, 32, 35, 42, 49, 56, 63, 64])
    return rng.getrandbits(bits) if bits else 0


def rand_number(rng):
    return rng.choice([1, 2, 15, 16, 2047, 2048, 262143, 262144, pbref.MAX_FIELD, rng.randint(1, pbref.MAX_FIELD)])


def rand_entry(rng):
    """Returns (driver entry bytes, reference encoding, expected decode_raw summary)."""
    kind = rng.choice([0, 1, 5, 2, 6])
    number = rand_number(rng)
    head = bytes([kind]) + struct.pack(">I", number)
    if kind == 0:
        v = rand_u64(rng)
        return head + struct.pack(">Q", v), pbref.varint_field(number, v)
    if kind == 1:
        v = rng.getrandbits(64)
        return head + struct.pack(">Q", v), pbref.fixed64_field(number, v)
    if kind == 5:
        v = rng.getrandbits(32)
        return head + struct.pack(">I", v), pbref.fixed32_field(number, v)
    if kind == 2:
        payload = bytes(rng.getrandbits(8) for _ in range(rng.choice([0, 1, 5, 127, 128, 300])))
        return head + struct.pack(">I", len(payload)) + payload, pbref.len_field(number, payload)
    values = [rand_u64(rng) for _ in range(rng.choice([0, 1, 3, 40]))]
    return head + struct.pack(">I", len(values)) + b"".join(struct.pack(">Q", v) for v in values), \
        pbref.packed_varints(number, values)


def rand_message(rng, n):
    entries = [rand_entry(rng) for _ in range(n)]
    return b"".join(e for e, _ in entries), b"".join(r for _, r in entries)


def varint_cases(rng, count):
    cases = []
    for v in [0, 1, 127, 128, 300, 16383, 16384, 2 ** 32 - 1, 2 ** 32, 2 ** 63 - 1, 2 ** 63, 2 ** 64 - 1]:
        cases.append(pbref.encode_varint(v))
    for _ in range(count):
        cases.append(pbref.encode_varint(rand_u64(rng)))
    malformed = [b"", b"\x80", b"\xff" * 9, b"\xff" * 10, b"\xff" * 11, b"\xff" * 9 + b"\x01",
                 b"\xff" * 9 + b"\x02", b"\xff" * 9 + b"\x7f", b"\x80" * 9 + b"\x01", b"\x80\x00",
                 b"\x80" * 9 + b"\x00", b"\x81\x80\x00", b"\x00", b"\x01\xff"]
    cases += malformed
    for _ in range(count):
        enc = pbref.encode_varint(rand_u64(rng))
        pad = rng.randint(1, 10 - len(enc)) if len(enc) < 10 else 0
        if pad:  # non-canonical: continuation bits then a zero byte
            enc = enc[:-1] + bytes([enc[-1] | 0x80]) + b"\x80" * (pad - 1) + b"\x00"
        cases.append(enc)
        cases.append(bytes(rng.getrandbits(8) for _ in range(rng.randint(0, 12))))
    return cases


def mutations(rng, data, count):
    out = [data[:k] for k in range(len(data))]  # every truncation
    for _ in range(count):
        b = bytearray(data)
        if not b:
            break
        op = rng.randint(0, 3)
        i = rng.randrange(len(b))
        if op == 0:
            b[i] = rng.getrandbits(8)
        elif op == 1:
            b[i] ^= 1 << rng.randrange(8)
        elif op == 2:
            b.insert(i, rng.getrandbits(8))
        else:
            del b[i]
        out.append(bytes(b))
    return out


def utf8_cases(rng, count):
    cases = [b"", b"a", "é".encode(), "€".encode(), "😀".encode(), b"\xc3", b"\xc0\x80", b"\xe0\x80\x80",
             b"\xed\xa0\x80", b"\xed\x9f\xbf", b"\xf4\x8f\xbf\xbf", b"\xf4\x90\x80\x80", b"\xf0\x8f\xbf\xbf",
             b"\xf5\x80\x80\x80", b"\xff", b"\x80", "a€😀b".encode()[:-2]]
    alphabet = [b"a", "é".encode(), "€".encode(), "😀".encode(), b"\x80", b"\xc3", b"\xed\xa0\x80", b"\xf4\x90"]
    for _ in range(count):
        cases.append(b"".join(rng.choice(alphabet) for _ in range(rng.randint(0, 8))))
        cases.append(bytes(rng.getrandbits(8) for _ in range(rng.randint(0, 6))))
    return cases


def raw_top_fields(text):
    """Top-level field numbers and scalar values from protoc --decode_raw output."""
    out = []
    for line in text.splitlines():
        if line.startswith(" "):
            continue
        m = re.match(r"^(\d+)(: (.*)| \{)$", line)
        if m:
            out.append((int(m.group(1)), m.group(3)))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kamotsu", required=True, type=Path)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    scale = 1 if args.quick else 5

    subprocess.run([str(args.kamotsu), "build"], cwd=HERE, check=True, capture_output=True)
    binary = HERE / "target/debug/prost_conformance"
    failures = 0
    totals = {}

    def check(name, recs, expected):
        nonlocal failures
        got = run_driver(binary, recs)
        bad = 0
        for r, g, e in zip(recs, got, expected):
            if g != e:
                bad += 1
                if bad <= 5:
                    print(f"MISMATCH {name}: op={r[0]} flag={r[1]} input={r[2][:48].hex()} got={g[0]},{g[1][:48].hex()} want={e[0]},{e[1][:48].hex()}")
        failures += bad
        totals[name] = (len(recs), bad)

    # The reference varint reader agrees with prost's own algorithm in prost mode.
    for c in varint_cases(rng, 200 * scale):
        try:
            mine = pbref.read_varint(c, 0, len(c), False)
        except pbref.WireError:
            mine = None
        try:
            theirs = pbref.prost_decode_varint(c)
        except pbref.WireError:
            theirs = None
        if mine != theirs:
            print("REFERENCE DISAGREES WITH PROST ALGORITHM", c.hex(), mine, theirs)
            failures += 1

    # 1. Varints.
    vc = varint_cases(rng, 400 * scale)
    recs = [(1, flag, c) for c in vc for flag in (0, 1)]
    check("read_varint", recs, [exp_read_varint(r[2], r[1] == 1) for r in recs])
    vals = [rand_u64(rng) for _ in range(500 * scale)] + [0, 127, 128, 2 ** 64 - 1]
    recs = [(3, 0, struct.pack(">Q", v)) for v in vals]
    check("push_varint", recs, [(0, pbref.encode_varint(v)) for v in vals])

    # 2. Field sequences, their mutations and random bytes, in both modes.
    msgs = []
    encs = []
    for _ in range(60 * scale):
        drv, ref = rand_message(rng, rng.randint(0, 6))
        encs.append((drv, ref))
        msgs.append(ref)
    inputs = list(msgs)
    for m in msgs[:20 * scale]:
        inputs += mutations(rng, m, 30)
    for _ in range(300 * scale):
        inputs.append(bytes(rng.getrandbits(8) for _ in range(rng.randint(0, 24))))
    # Keys at the edges: tag 0, groups, wire types 6 and 7, keys above 32 bits.
    inputs += [b"\x00\x01", b"\x0b\x0c", b"\x0c", b"\x0e\x00", b"\x0f\x00",
               pbref.encode_varint(2 ** 32) + b"\x00", pbref.encode_varint(2 ** 32 - 8) + b"\x00",
               pbref.encode_varint(pbref.MAX_FIELD * 8 + 2) + b"\x00", b"\x0a\x80\x00", b"\x08\x80\x00"]
    recs = [(2, flag, c) for c in inputs for flag in (0, 1)]
    check("read_field", recs, [exp_read_fields(r[2], r[1] == 1) for r in recs])
    recs = [(8, flag, c) for c in inputs for flag in (0, 1)]
    check("count_fields", recs, [exp_count_fields(r[2], r[1] == 1) for r in recs])

    # protoc acceptance oracle (prost mode).
    oracle_checked = oracle_bad = 0
    sample = inputs if not args.quick else rng.sample(inputs, min(len(inputs), 400))
    decided = [c for c in sample if exp_read_fields(c, False)[0] in
               (0, code_of("Truncated"), code_of("LengthOverrun"), code_of("FieldNumber"))]
    for c, (ok, _) in zip(decided, protoc_many(decided)):
        status, _ = exp_read_fields(c, False)
        oracle_checked += 1
        if status == 0 and not ok:
            oracle_bad += 1
            print("PROTOC REFUSES WHAT MAKOTO ACCEPTS", c[:48].hex())
        elif status != 0 and ok:
            oracle_bad += 1
            print("PROTOC ACCEPTS WHAT MAKOTO REFUSES", status, c[:48].hex())
    failures += oracle_bad
    totals["protoc acceptance"] = (oracle_checked, oracle_bad)

    # 3. Encoders: every path agrees with the reference bytes, and protoc parses them.
    recs = [(4, 0, drv) for drv, _ in encs]
    check("encode", recs, [(0, ref) for _, ref in encs])
    parsed_bad = 0
    parsed = protoc_many([ref for _, ref in encs[:40 * scale]])
    for (drv, ref), (ok, text) in zip(encs[:40 * scale], parsed):
        fields = pbref.fields(ref)
        top = raw_top_fields(text)
        want = [f[0] for f in fields]
        if not ok or [t[0] for t in top] != want:
            parsed_bad += 1
            print("PROTOC PARSE DIFFERS", ok, ref[:48].hex())
            continue
        for (number, wt, value, _, _), (_, shown) in zip(fields, top):
            if wt == 0 and shown != str(value):
                parsed_bad += 1
                print("PROTOC VARINT DIFFERS", number, value, shown)
    failures += parsed_bad
    totals["protoc parses encoder output"] = (min(len(encs), 40 * scale), parsed_bad)

    # 4. Packed runs, UTF-8 and zigzag.
    packed = [b"".join(pbref.encode_varint(rand_u64(rng)) for _ in range(rng.randint(0, 9))) for _ in range(200 * scale)]
    packed += [p[:-1] for p in packed if p] + [b"\x80", b"\x80\x00", b"\xff" * 10 + b"\x01"]
    recs = [(6, flag, c) for c in packed for flag in (0, 1)]
    check("count_packed_varints", recs,
          [exp_count(pbref.count_packed_varints, r[2], 0, len(r[2]), r[1] == 1) for r in recs])
    uc = utf8_cases(rng, 400 * scale)
    recs = [(5, 0, c) for c in uc]
    check("utf8_valid", recs, [(0, bytes([1 if pbref.utf8_valid(c) else 0])) for c in uc])
    zs = [0, 1, 2 ** 63 - 1, 2 ** 63, 2 ** 64 - 1] + [rng.getrandbits(64) for _ in range(300 * scale)]
    recs = [(7, 0, struct.pack(">Q", z)) for z in zs]

    def zz(z):
        n = z - 2 ** 64 if z >= 2 ** 63 else z
        a = pbref.zigzag(n) & pbref.U64
        b = pbref.unzigzag(z) & pbref.U64
        return 0, struct.pack(">QQ", a, b)
    check("zigzag", recs, [zz(z) for z in zs])

    for name, (n, bad) in totals.items():
        print(f"{name}: {n} cases, {bad} mismatches")
    print("FAIL" if failures else "PASS", f"({failures} failures)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
