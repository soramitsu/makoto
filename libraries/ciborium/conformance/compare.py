"""Conformance of the Makoto ciborium package against an independent Python reference.

Cases: the RFC 8949 Appendix A examples (the subset must decode to the listed value
and re-encode to the same bytes; floats, tags, undefined, other simple values and
indefinite lengths must be refused), the operator gateway's CBOR known answers, a
malformed corpus (non-canonical heads, reserved and indefinite forms, truncation at
every byte, depth bombs, entry-count bombs, duplicate keys, trailing bytes, invalid
UTF-8, tags and floats) and seeded random values with random head widths and
mutations. Every case runs under several modes and limits; each output line must
match reference.py exactly: the accept/reject decision, the refusal reason, the end
position, the decoded value, the encoder's output and the map lookups. Last, one map is
decoded with its large value in the first entry and in the last: the decoder may not take
much longer over the first, because an attacker chooses the order.

Run from anywhere (standard library only):
    python3.12 libraries/ciborium/conformance/compare.py --kamotsu <path to kamotsu>
"""
import argparse
import random
import resource
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import reference as ref  # noqa: E402

BINARY = HERE / "target/debug/ciborium_conformance"
CANONICAL, EXACT, REENCODE, LOOKUP = 1, 2, 4, 8
LIMITS = [(8, 64), (16, 256), (2, 3), (0, 64), (64, 1000)]
MODES = [EXACT | REENCODE | LOOKUP, CANONICAL | EXACT | REENCODE, REENCODE | LOOKUP, CANONICAL | REENCODE]


# ---------------------------------------------------------------- values

def py(value):
    """A Python value (int, bytes, str, list, dict, bool, None) as a reference tuple."""
    if value is False:
        return ("s", 20)
    if value is True:
        return ("s", 21)
    if value is None:
        return ("s", 22)
    if isinstance(value, int):
        return ("u", value) if value >= 0 else ("n", -1 - value)
    if isinstance(value, bytes):
        return ("b", value)
    if isinstance(value, str):
        return ("t", value.encode("utf-8"))
    if isinstance(value, list):
        return ("a", tuple(py(v) for v in value))
    if isinstance(value, dict):
        return ("m", tuple((py(k), py(v)) for k, v in value.items()))
    raise TypeError(value)


# RFC 8949 Appendix A, the examples inside the subset: (value, encoding).
APPENDIX_A = [
    (0, "00"), (1, "01"), (10, "0a"), (23, "17"), (24, "1818"), (25, "1819"), (100, "1864"),
    (1000, "1903e8"), (1000000, "1a000f4240"), (1000000000000, "1b000000e8d4a51000"),
    (18446744073709551615, "1bffffffffffffffff"), (-18446744073709551616, "3bffffffffffffffff"),
    (-1, "20"), (-10, "29"), (-100, "3863"), (-1000, "3903e7"),
    (False, "f4"), (True, "f5"), (None, "f6"),
    (b"", "40"), (b"\x01\x02\x03\x04", "4401020304"),
    ("", "60"), ("a", "6161"), ("IETF", "6449455446"), ("\"\\", "62225c"), ("\u00fc", "62c3bc"),
    ("\u6c34", "63e6b0b4"), ("\U00010151", "64f0908591"),
    ([], "80"), ([1, 2, 3], "83010203"), ([1, [2, 3], [4, 5]], "8301820203820405"),
    (list(range(1, 26)), "98190102030405060708090a0b0c0d0e0f101112131415161718181819"),
    ({}, "a0"), ({1: 2, 3: 4}, "a201020304"), ({"a": 1, "b": [2, 3]}, "a26161016162820203"),
    (["a", {"b": "c"}], "826161a161626163"),
    ({"a": "A", "b": "B", "c": "C", "d": "D", "e": "E"}, "a56161614161626142616361436164614461656145"),
]

# RFC 8949 Appendix A, the examples outside the subset (all refused).
APPENDIX_A_REFUSED = [
    "c249010000000000000000", "c349010000000000000000",
    "f90000", "f98000", "f93c00", "fb3ff199999999999a", "f93e00", "f97bff", "fa47c35000",
    "fa7f7fffff", "fb7e37e43c8800759c", "f90001", "f90400", "f9c400", "fbc010666666666666",
    "f97c00", "f97e00", "f9fc00", "fa7f800000", "fa7fc00000", "faff800000",
    "fb7ff0000000000000", "fb7ff8000000000000", "fbfff0000000000000",
    "f7", "f0", "f8ff",
    "c074323031332d30332d32315432303a30343a30305a", "c11a514b67b0", "c1fb41d452d9ec200000",
    "d74401020304", "d818456449455446", "d82076687474703a2f2f7777772e6578616d706c652e636f6d",
    "5f42010243030405ff", "7f657374726561646d696e67ff", "9fff", "9f018202039f0405ffff",
    "9f01820203820405ff", "83018202039f0405ff", "83019f0203ff820405",
    "9f0102030405060708090a0b0c0d0e0f101112131415161718181819ff",
    "bf61610161629f0203ffff", "826161bf61626163ff", "bf6346756ef563416d7421ff",
]

# operator-gateway/src/webauthn.rs, test `strict_cbor_decoder_rejects_ambiguous_or_unbounded_input`
# and the accept case it builds on: (encoding, accepted) under the gateway limits, exact.
GATEWAY = [
    ("a10120", True),
    ("a20100" "0100", False),          # duplicate key
    ("5fff", False),                   # indefinite length
    ("c000", False),                   # tag
    ("f90000", False),                 # float
    ("0100", False),                   # trailing byte
    ("5affffffff", False),             # truncated
    ("81" * 10 + "00", False),         # nesting deeper than 8
    ("81" * 8 + "00", True),           # nesting of exactly 8
]


# ---------------------------------------------------------------- corpus

def head_width(major, arg, width):
    """A head with an explicit argument width (1 = inline, else 2, 3, 5 or 9 bytes)."""
    if width == 1:
        return bytes([(major << 5) | arg])
    info = {2: 24, 3: 25, 5: 26, 9: 27}[width]
    return bytes([(major << 5) | info]) + arg.to_bytes(width - 1, "big")


def malformed():
    out = []
    # Non-canonical heads for every major type that takes an argument.
    for major in (0, 1, 2, 3, 4, 5):
        for arg in (0, 1, 23, 24, 255, 256, 65535, 65536):
            for width in (2, 3, 5, 9):
                if arg < (1 << (8 * (width - 1))):
                    body = b""
                    if major in (2, 3):
                        body = b"a" * min(arg, 300)
                        if arg > 300:
                            continue
                    if major in (4, 5):
                        if arg > 40:
                            continue
                        body = b"\x00" * (arg * (2 if major == 5 else 1))
                        if major == 5:
                            body = b"".join(bytes([i % 24]) + b"\x00" for i in range(arg)) if arg <= 24 else None
                            if body is None:
                                continue
                    out.append(head_width(major, arg, width) + body)
    # Reserved and indefinite additional information, break, every simple and float form.
    for major in range(8):
        for info in (28, 29, 30, 31):
            out.append(bytes([(major << 5) | info]))
            out.append(bytes([(major << 5) | info, 0, 0, 0, 0, 0, 0, 0, 0]))
    for b in range(0xE0, 0x100):
        out.append(bytes([b]) + b"\x00" * 8)
    for b in range(256):
        out.append(b"\xf8" + bytes([b]))
    # Tags of every width.
    for b in range(0xC0, 0xE0):
        out.append(bytes([b]) + b"\x00" * 9)
    # Truncation: argument bytes and payloads.
    for b in (0x18, 0x19, 0x1A, 0x1B, 0x38, 0x58, 0x59, 0x5A, 0x5B, 0x78, 0x98, 0xB8):
        for n in range(0, 9):
            out.append(bytes([b]) + b"\x01" * n)
    out += [bytes.fromhex(h) for h in (
        "", "41", "6261", "82", "8201", "a1", "a101", "a20102", "5b" + "ff" * 8,
        "7b" + "ff" * 8, "9b" + "ff" * 8, "bb" + "ff" * 8, "5b7fffffffffffffff",
        "9b0000000100000000", "bb0000000100000000", "5a00010000", "79ffff",
    )]
    # Depth bombs.
    for n in list(range(0, 20)) + [63, 64, 65, 66, 100, 1000, 8000]:
        out.append(b"\x81" * n + b"\x00")
        out.append(b"\xa1\x00" * n + b"\x00")
        out.append(b"\x81" * n)
    out.append(b"\x81" * 3000 + b"\xa1\x00" * 1000 + b"\x00")
    # Entry-count bombs.
    for n in (2, 3, 4, 63, 64, 65, 255, 256, 257, 1000):
        out.append(ref.head(4, n) + b"\x00" * n)
        out.append(ref.head(5, n) + b"".join(ref.encode(("u", i)) + b"\x00" for i in range(n)))
        out.append(ref.head(4, n) + b"\x00" * (n - 1))
    # Duplicate keys, by decoded value.
    out += [bytes.fromhex(h) for h in (
        "a201000100", "a2616100616101", "a2416100616100", "a20100180100", "a201001900010000",
        "a2810100810100", "a2a1010200a1010200", "a2200001", "a2f400f500", "a2f600f600",
        "a2400040", "a240006000", "a3010002000100", "a301000200020000", "a2820102008201020000",
        "a28201020082010300", "a2a10102000a1010300", "a1a20100010000", "81a2010001000",
        "a2390100390100", "a2380100390001", "a2190100190100", "a26161006161",
    ) if len(h) % 2 == 0]
    # Trailing bytes.
    out += [bytes.fromhex(h) for h in ("0000", "a0ff", "8000", "6161ff", "f600", "a1010200")]
    # UTF-8.
    for h in ("80", "c0", "c080", "c1bf", "eda080", "edbfbf", "f4908080", "ff", "c328", "e08080",
              "f0808080", "7f", "dfbf", "efbfbf", "f48fbfbf", "e282ac", "f09f9880", "e282", "f09f98",
              "c2", "e0a080", "f0908080", "ed9fbf", "ee8080", "f8888080", "fe", "61c3", "c3a9"):
        raw = bytes.fromhex(h)
        out.append(ref.head(3, len(raw)) + raw)
        out.append(ref.head(2, len(raw)) + raw)
    # Integer edges.
    for v in (0, 23, 24, 255, 256, 65535, 65536, 2**32 - 1, 2**32, 2**63 - 1, 2**63, 2**64 - 1):
        out.append(ref.head(0, v))
        out.append(ref.head(1, v))
    return out


def wide_maps():
    """Maps wider than one pass of the duplicate check compares, without and with one
    repeated key at chosen positions."""
    def entries(keys):
        return b"\xb9" + struct.pack(">H", len(keys)) + b"".join(ref.encode(py(k)) + b"\x00" for k in keys)
    out = []
    for n in (63, 64, 65, 128, 129, 200, 256):
        out.append(entries(range(n)))
        for first, second in ((0, 1), (0, 63), (0, 64), (63, 64), (64, 65), (1, 127), (64, 128), (127, 128), (0, n - 1), (n - 2, n - 1)):
            if first < second < n:
                keys = list(range(n))
                keys[second] = keys[first]
                out.append(entries(keys))
    return out


def random_value(rng, depth):
    kind = rng.randrange(9 if depth < 4 else 7)
    if kind == 0:
        return ("u", rng.choice([rng.randrange(24), rng.randrange(256), rng.randrange(65536),
                                 rng.randrange(2**32), rng.randrange(2**64)]))
    if kind == 1:
        return ("n", rng.choice([rng.randrange(24), rng.randrange(2**16), rng.randrange(2**64)]))
    if kind == 2:
        return ("b", bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 5, 24, 40]))))
    if kind == 3:
        text = "".join(rng.choice("aZ09-\u00e9\u6c34\U0001f600") for _ in range(rng.randrange(8)))
        return ("t", text.encode("utf-8"))
    if kind in (4, 5, 6):
        return ("s", rng.choice([20, 21, 22]))
    if kind == 7:
        return ("a", tuple(random_value(rng, depth + 1) for _ in range(rng.randrange(5))))
    entries, keys = [], set()
    for _ in range(rng.randrange(5)):
        key = random_value(rng, depth + 1)
        if rng.random() < 0.1 and entries:
            key = rng.choice(entries)[0]
        entries.append((key, random_value(rng, depth + 1)))
        keys.add(key)
    return ("m", tuple(entries))


def random_encode(rng, value):
    """An encoding of `value` with some heads in a longer form than necessary."""
    kind = value[0]

    def h(major, arg):
        widths = [w for w in (1, 2, 3, 5, 9) if (w == 1 and arg < 24) or (w > 1 and arg < 1 << (8 * (w - 1)))]
        return head_width(major, arg, widths[0] if rng.random() < 0.85 else rng.choice(widths))

    if kind in ("u", "n"):
        return h(0 if kind == "u" else 1, value[1])
    if kind in ("b", "t"):
        return h(2 if kind == "b" else 3, len(value[1])) + value[1]
    if kind == "a":
        return h(4, len(value[1])) + b"".join(random_encode(rng, v) for v in value[1])
    if kind == "m":
        return h(5, len(value[1])) + b"".join(random_encode(rng, k) + random_encode(rng, v) for k, v in value[1])
    return bytes([0xE0 | value[1]])


def mutate(rng, data):
    data = bytearray(data)
    choice = rng.randrange(5)
    if choice == 0 and data:
        data[rng.randrange(len(data))] ^= 1 << rng.randrange(8)
    elif choice == 1 and data:
        del data[rng.randrange(len(data)):]
    elif choice == 2:
        data.insert(rng.randrange(len(data) + 1), rng.randrange(256))
    elif choice == 3:
        data += bytes([rng.randrange(256)])
    elif data:
        data[rng.randrange(len(data))] = rng.randrange(256)
    return bytes(data)


# ---------------------------------------------------------------- expectations

def lookups(data, max_depth, max_items, canonical):
    """The value start for get_text("authData") and get_int(1, 3, -1, -2) on the
    top-level map, or "-" (not a map, or no such key)."""
    keys = [("t", b"authData"), ("u", 1), ("u", 3), ("n", 0), ("n", 1)]
    found = {}
    if not data or data[0] >> 5 != 5:
        return ["-"] * len(keys)
    count, pos = ref._argument(data, 1, len(data), data[0] & 0x1F, canonical)
    limits = (max_depth, max_items, canonical)
    for _ in range(count):
        key, pos = ref._decode(data, pos, len(data), 1, limits)
        if key not in found:
            found[key] = pos
        _, pos = ref._decode(data, pos, len(data), 1, limits)
    return [str(found[k]) if k in found else "-" for k in keys]


def expected(data, mode, max_depth, max_items):
    canonical = bool(mode & CANONICAL)
    result = ref.decode(data, max_depth, max_items, canonical, bool(mode & EXACT))
    if result[0] == "err":
        return "err " + result[1]
    line = "ok %d %s" % (result[2], ref.dump(result[1]))
    if mode & REENCODE:
        line += " " + ref.encode(result[1]).hex()
    if mode & LOOKUP:
        line += " " + " ".join(lookups(data[:result[2]], max_depth, max_items, canonical))
    return line


def record(data, mode, max_depth, max_items):
    return bytes([mode, max_depth]) + struct.pack(">HH", max_items, len(data)) + data


def run(binary, records):
    r = subprocess.run([str(binary)], input=b"".join(records), capture_output=True, env={"PATH": ""})
    if r.returncode != 0:
        raise RuntimeError(f"driver exited with {r.returncode}: {r.stderr[-400:]!r}")
    return r.stdout.decode().splitlines()


def entry_order_ratio(binary):
    """CPU time for a map whose first value is large over the time for the same map with
    the large value last, the least of three measurements. A repeated key makes both
    refusals, so that no output is written and the check itself is measured."""
    large = b"\x00" + ref.encode(py([[0] * 255] * 50))
    small = b"".join(ref.encode(py(k)) + b"\x00" for k in [*range(1, 255), 1])
    refused = expected(b"\xb9\x01\x00" + large + small, EXACT, 16, 256)

    def cost(body):
        before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
        lines = run(binary, [record(b"\xb9\x01\x00" + body, EXACT, 16, 256)] * 100)
        if lines != [refused] * 100:
            raise RuntimeError(f"the entry-order maps gave {lines[:1]}, not {refused}")
        return resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime - before
    return min(cost(large + small) / cost(small + large) for _ in range(3))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--random", type=int, default=4000)
    parser.add_argument("--seed", type=int, default=20261218)
    args = parser.parse_args()
    if not args.skip_build:
        subprocess.run([str(args.kamotsu.resolve()), "--package", str(HERE), "build"], check=True)

    failures = 0

    # Appendix A: the reference must agree with the RFC before it is used as the oracle.
    for value, encoding in APPENDIX_A:
        data = bytes.fromhex(encoding)
        got = ref.decode(data, 8, 64, True, True)
        if got[0] != "ok" or got[1] != py(value) or ref.encode(got[1]) != data:
            print(f"reference disagrees with RFC 8949 Appendix A on {encoding}: {got}")
            failures += 1
    for encoding in APPENDIX_A_REFUSED:
        if ref.decode(bytes.fromhex(encoding))[0] != "err":
            print(f"reference accepts {encoding}, outside the subset")
            failures += 1
    for encoding, accepted in GATEWAY:
        if (ref.decode(bytes.fromhex(encoding), 8, 64, False, True)[0] == "ok") != accepted:
            print(f"reference disagrees with the gateway known answer {encoding}")
            failures += 1

    groups = {
        "rfc8949-appendix-a": [bytes.fromhex(e) for _, e in APPENDIX_A],
        "rfc8949-appendix-a-refused": [bytes.fromhex(e) for e in APPENDIX_A_REFUSED],
        "gateway-known-answers": [bytes.fromhex(e) for e, _ in GATEWAY],
        "malformed": malformed(),
        "wide-maps": wide_maps(),
    }
    # Truncation at every byte of every accepted corpus entry.
    truncated = []
    for name in ("rfc8949-appendix-a", "gateway-known-answers"):
        for data in groups[name]:
            truncated += [data[:i] for i in range(len(data))]
    groups["truncated-prefixes"] = truncated
    rng = random.Random(args.seed)
    values = [random_value(rng, 0) for _ in range(args.random)]
    groups["random"] = [random_encode(rng, v) for v in values]
    groups["random-mutated"] = [mutate(rng, random_encode(rng, v)) for v in values]

    binary = BINARY
    total_cases = total_lines = 0
    for name, corpus in groups.items():
        records, wants = [], []
        for data in corpus:
            if len(data) > 16384:
                continue
            for mode in MODES:
                for max_depth, max_items in LIMITS:
                    records.append(record(data, mode, max_depth, max_items))
                    wants.append((data, mode, max_depth, max_items, expected(data, mode, max_depth, max_items)))
        lines = run(binary, records)
        if len(lines) != len(wants):
            print(f"{name}: {len(lines)} lines for {len(wants)} records")
            failures += 1
            continue
        bad = 0
        accepted = 0
        for line, (data, mode, d, n, want) in zip(lines, wants):
            accepted += want.startswith("ok")
            if line != want:
                bad += 1
                if bad <= 5:
                    print(f"{name}: {data.hex()[:80]} mode={mode} depth={d} items={n}\n  makoto:    {line[:200]}\n  reference: {want[:200]}")
        failures += bad
        total_cases += len(corpus)
        total_lines += len(lines)
        print(f"{name}: {len(corpus)} inputs, {len(lines)} records, {accepted} accepted, {bad} mismatches")

    # The gateway known answers under the gateway's own limits, against the Rust test.
    lines = run(binary, [record(bytes.fromhex(e), EXACT, 8, 64) for e, _ in GATEWAY])
    for (encoding, accepted), line in zip(GATEWAY, lines):
        if line.startswith("ok") != accepted:
            print(f"gateway known answer {encoding}: {line}")
            failures += 1
    print(f"gateway known answers: {len(GATEWAY)} checked")
    ratio = entry_order_ratio(binary)
    print(f"entry order: a large first value takes {ratio:.1f} times as long as a large last value")
    if ratio > 4:
        print("the duplicate check steps over the values once per key")
        failures += 1
    print(f"total: {total_cases} inputs, {total_lines} records, {failures} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
