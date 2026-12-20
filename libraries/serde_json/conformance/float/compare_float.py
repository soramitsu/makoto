"""Differential tests of the Makoto json_float module (serde_json lane).

Builds the `float_vectors` driver natively and compares, line by line:

* `from_parts(positive, significand, exponent)` with serde_json 1.0.151's
  `f64_from_parts` (no `float_roundtrip`), re-implemented here with Python
  floats: `float(significand)` (round half even, as Rust's `u64 as f64`), then
  the same loop with Python's IEEE binary64 `*` and `/` and
  POW10 = [float('1e%d' % k) for k in range(309)]. An infinite product or a
  too-large exponent with a non-zero value is NumberOutOfRange (bits
  0x7ff0000000000000). The driver also prints `shortest` of every result.
* `shortest(bits, out, at)` with the text zmij 1.0.23 prints: the digits and
  decimal exponent of Python's `repr` (shortest round trip, closest), laid
  out with `decimal.Decimal` formatting: plain notation (plus ".0" when there
  is no point) for decimal exponents -5..=15, otherwise `d.ddde±x`. Also the
  refusal when the text does not fit in `out[at..]` and for non-finite input,
  and that no byte outside the returned range was written.

`--zmij-model` additionally checks zmij_model.py (a Python transliteration
of zmij's algorithm) against the same oracle on the shortest corpus.

Run: python3.12 -I conformance/float/compare_float.py --kamotsu $K
"""
import argparse
import math
import os
import random
import struct
import subprocess
import sys
import time
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT_OF_RANGE = 0x7FF0000000000000
I32_MIN, I32_MAX = -(2**31), 2**31 - 1
U64_MAX = 2**64 - 1
POW10 = [float("1e%d" % k) for k in range(309)]


def bits_of(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def float_of(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


# --- oracles -----------------------------------------------------------------

def serde_from_parts(positive, significand, exponent):
    """serde_json de.rs f64_from_parts (cfg not float_roundtrip)."""
    f = float(significand)
    while True:
        a = abs(exponent)  # wrapping_abs; i32::MIN gives a huge index either way
        if a < len(POW10):
            if exponent >= 0:
                f *= POW10[a]
                if math.isinf(f):
                    return OUT_OF_RANGE
            else:
                f /= POW10[a]
            break
        if f == 0.0:
            break
        if exponent >= 0:
            return OUT_OF_RANGE
        f /= 1e308
        exponent += 308
    return bits_of(f if positive else -f)


def zmij_text(b):
    """The text zmij 1.0.23 Buffer::format gives for finite bits `b`."""
    x = float_of(b)
    assert math.isfinite(x)
    sign = "-" if b >> 63 else ""
    if x == 0.0:
        return sign + "0.0"
    d = Decimal(repr(abs(x))).normalize()
    e = d.adjusted()
    if -5 <= e <= 15:
        t = format(d, "f")
        if "." not in t:
            t += ".0"
    else:
        t = format(d, "e")
    return sign + t


def text_or_none(b):
    if (b >> 52) & 0x7FF == 0x7FF:
        return "none"
    return zmij_text(b)


def fit_line(b, capacity, at):
    if (b >> 52) & 0x7FF == 0x7FF:
        return "none"
    t = zmij_text(b)
    if at > capacity or len(t) > capacity - at:
        return "none"
    return t


# --- records -----------------------------------------------------------------

def rec_p(positive, significand, exponent):
    return b"p" + bytes([1 if positive else 0]) + significand.to_bytes(8, "big") + \
        (exponent & 0xFFFFFFFF).to_bytes(4, "big")


def rec_s(b, capacity=64, at=0):
    return b"s" + b.to_bytes(8, "big") + bytes([capacity, at])


SIGNIFICANDS = sorted(set([
    0, 1, 2, 3, 5, 7, 9, 10, 11, 15, 99, 100, 101, 123456789,
    2**52 - 1, 2**52, 2**52 + 1, 2**53 - 1, 2**53, 2**53 + 1, 2**53 + 2, 2**53 + 3,
    2**54 - 1, 2**54 + 1, 2**62, 2**63 - 1, 2**63, 2**63 + 1, 2**64 - 2, U64_MAX,
    10**15, 10**16 - 1, 10**16, 10**17, 10**18, 10**19, 9999999999999999999,
    17976931348623157, 17976931348623158, 17976931348623159, 179769313486231570,
    22250738585072014, 22250738585072011, 22250738585072009,
    49406564584124654, 4940656458412465, 24703282292062327, 24703282292062328,
    9007199254740993, 4503599627370497, 12345678901234567890, 11111111111111111111,
    7205759403792794, 3602879701896397, 2**40 + 12345, 31415926535897932,
]))

EXPONENTS = sorted(set(
    list(range(-400, 401)) + list(range(-660, -600)) + list(range(-330, -299)) +
    list(range(300, 321)) +
    [-1100, -1000, -924, -925, -926, -1500, -2000, -10**6, -10**9, 10**6, 10**9,
     I32_MIN, I32_MIN + 1, I32_MIN + 307, I32_MIN + 308, I32_MAX, I32_MAX - 1, -616, -617]
))


def from_parts_corpus(n_random, seed):
    out = []
    for s in SIGNIFICANDS:
        for e in EXPONENTS:
            out.append((True, s, e))
            out.append((False, s, e))
    rng = random.Random(seed)
    for _ in range(n_random):
        positive = rng.random() < 0.5
        k = rng.random()
        if k < 0.3:
            s = rng.getrandbits(64)
        elif k < 0.6:
            s = rng.randrange(10 ** rng.randint(1, 19))
        elif k < 0.8:
            s = rng.getrandbits(rng.randint(1, 64))
        else:
            # near powers of two and ten
            base = (2 ** rng.randint(0, 63)) if rng.random() < 0.5 else 10 ** rng.randint(0, 19)
            s = max(0, min(U64_MAX, base + rng.randint(-3, 3)))
        k = rng.random()
        if k < 0.7:
            e = rng.randint(-400, 400)
        elif k < 0.85:
            e = rng.randint(-700, 330)
        elif k < 0.95:
            e = rng.randint(-5000, 5000)
        else:
            e = rng.randint(I32_MIN, I32_MAX)
        out.append((positive, s, e))
    return out


def hard_cases(seed):
    """Triples aimed at the rounding paths random inputs almost never reach:
    exact ties (and their neighbours) in `u64 as f64`, in `f * 10^k` for the
    exact powers (k <= 22) and for the inexact ones (k > 22), and divisions
    landing in the subnormal range."""
    rng = random.Random(seed)
    out = []
    # u64 -> f64: the low (b - 53) bits are exactly half an ulp, or +-1.
    for b in range(54, 65):
        for _ in range(400):
            top = rng.getrandbits(53) | (1 << 52)
            tie = (top << (b - 53)) | (1 << (b - 54))
            for d in (-1, 0, 1):
                s = tie + d
                if 0 <= s <= U64_MAX:
                    out.append((rng.random() < 0.5, s, 0))
    # f * 10^k, k <= 22: v * 5^k of exactly 54 bits (a tie) or 55-56 bits.
    for k in range(1, 23):
        p5 = 5**k
        for _ in range(1500):
            bits = rng.choice((54, 54, 55, 56))
            lo, hi = -(-(1 << (bits - 1)) // p5), (1 << bits) // p5
            if lo >= hi:
                continue
            v = rng.randrange(lo, hi) | 1
            j = rng.randint(0, max(0, 63 - v.bit_length()))
            s = v << j
            if s <= U64_MAX:
                out.append((rng.random() < 0.5, s, k))
    # f * POW10[k], k > 22: solve for f with an exact tie in the 106-bit product.
    for k in range(23, 309):
        m = bits_of(POW10[k]) & ((1 << 52) - 1) | (1 << 52)
        z = (m & -m).bit_length() - 1
        m_odd = m >> z
        for r in range(40, 56):
            inv = pow(m_odd, -1, 1 << r)
            f = ((1 << (r - 1)) * inv) % (1 << r)
            for cand in (f, f + (1 << r), f | (1 << 52)):
                if 0 < cand < 1 << 53:
                    prod = cand * m
                    cut = prod.bit_length() - 53
                    low = prod & ((1 << cut) - 1) if cut > 0 else 0
                    if cut > 0 and low == 1 << (cut - 1):
                        out.append((True, cand, k))
                        out.append((False, cand, k))
                        out.append((True, cand + 1, k))
                        out.append((True, cand - 1, k))
    # Divisions into the subnormal range and its edge.
    for _ in range(100000):
        s = rng.getrandbits(64) if rng.random() < 0.5 else rng.randrange(1, 10 ** rng.randint(1, 19))
        out.append((rng.random() < 0.5, s, rng.randint(-345, -300)))
    return out


def is_tie(s, k):
    """Whether float(s) * POW10[k] is exactly halfway between two doubles
    (normal range), computed with integers."""
    f = float(s)
    if f == 0.0:
        return False
    mf, ef = math.frexp(f)
    mp, ep = math.frexp(POW10[k])
    prod = int(mf * 2**53) * int(mp * 2**53)
    cut = prod.bit_length() - 53
    return cut > 0 and prod & ((1 << cut) - 1) == 1 << (cut - 1)


def shortest_corpus(n_random, seed):
    vals = set()
    specials = [0.0, -0.0, 5e-324, -5e-324, 1e-323, 2.2250738585072014e-308,
                2.225073858507201e-308, 2.2250738585072009e-308, 1.7976931348623157e308,
                -1.7976931348623157e308, 1.0, -1.0, 0.1, 0.2, 0.3, 1.5, 2.5, 123.456,
                9007199254740993.0, 9007199254740992.0, 9007199254740994.0,
                1e15, 1e16, 9.999999999999998e15, 999999999999999.9, 1e-5, 1e-6,
                9.999999999999999e-6, 0.00001234, 1234.5e-9, 1e22, 1e23, 5e-310,
                4.9406564584124654e-324, 2.4703282292062327e-324,
                123456789012345678.0, 1234567890123456.7, 0.1 + 0.2, 1 / 3, 2 / 3,
                math.pi, math.e, 1e300, 1.5e300, -9.223372036854776e18, 1e-7]
    for x in specials:
        vals.add(bits_of(x))
    for k in range(-1074, 1024):  # every power of two
        vals.add(bits_of(math.ldexp(1.0, k)))
        b = bits_of(math.ldexp(1.0, k))
        for d in (-2, -1, 1, 2):
            if 0 < b + d < OUT_OF_RANGE:
                vals.add(b + d)
    for k in range(-323, 309):  # powers of ten and neighbours
        b = bits_of(float("1e%d" % k))
        for d in range(-3, 4):
            if 0 < b + d < OUT_OF_RANGE:
                vals.add(b + d)
    for k in range(1, 5000):  # subnormal ends
        vals.add(k)
        vals.add((1 << 52) - k)
        vals.add((1 << 52) + k)
        vals.add(0x7FEFFFFFFFFFFFFF - k + 1)
    for k in range(1, 3000):  # small integers and simple fractions
        vals.add(bits_of(float(k)))
        vals.add(bits_of(k / 1000))
        vals.add(bits_of(k * 1e15))
    base = sorted(vals)
    out = []
    for b in base:
        out.append(b)
        out.append(b | (1 << 63))
    rng = random.Random(seed)
    for _ in range(n_random):
        exp = rng.randrange(0, 2047)
        out.append((rng.getrandbits(1) << 63) | (exp << 52) | rng.getrandbits(52))
    nonfinite = [OUT_OF_RANGE, 0xFFF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001,
                 0xFFFFFFFFFFFFFFFF, 0x7FFFFFFFFFFFFFFF]
    return out, nonfinite


def run_native(binary, records, chunk=200000):
    lines = []
    for i in range(0, len(records), chunk):
        data = b"".join(records[i:i + chunk])
        r = subprocess.run([binary], input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if r.returncode != 0:
            sys.stderr.write(r.stderr.decode("utf-8", "replace"))
            raise SystemExit(f"driver failed with status {r.returncode} in chunk {i // chunk}")
        out = r.stdout.decode("ascii").split("\n")
        if out and out[-1] == "":
            out.pop()
        if len(out) != len(records[i:i + chunk]):
            raise SystemExit(f"driver printed {len(out)} lines for {len(records[i:i + chunk])} records")
        lines.extend(out)
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--random", type=int, default=1000000,
                        help="random records of each kind")
    parser.add_argument("--seed", type=int, default=754)
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--zmij-model", action="store_true",
                        help="also check zmij_model.py against the oracle")
    args = parser.parse_args()
    kamotsu = args.kamotsu.resolve(strict=True)
    env = dict(os.environ, XDG_CACHE_HOME=str(HERE / "target" / "xdg-cache"))
    if not args.skip_build:
        t = time.time()
        subprocess.run([kamotsu, "--package", HERE, "build"], check=True, env=env)
        print(f"build: {time.time() - t:.0f} s", flush=True)
    binary = HERE / "target" / "debug" / "float_vectors"

    t = time.time()
    hard = hard_cases(args.seed + 3)
    triples = from_parts_corpus(args.random, args.seed) + hard
    shorts, nonfinite = shortest_corpus(args.random, args.seed + 1)
    records, expected, labels = [], [], []
    oor = zero = sub = 0
    for positive, s, e in triples:
        b = serde_from_parts(positive, s, e)
        if b == OUT_OF_RANGE:
            oor += 1
        elif b & ~(1 << 63) == 0:
            zero += 1
        elif (b >> 52) & 0x7FF == 0:
            sub += 1
        records.append(rec_p(positive, s, e))
        expected.append(f"{b:016x} {text_or_none(b)}")
        labels.append(f"from_parts({positive}, {s}, {e})")
    n_p = len(records)
    for b in shorts + nonfinite:
        records.append(rec_s(b))
        expected.append(text_or_none(b))
        labels.append(f"shortest({b:#018x})")
    n_s = len(records) - n_p
    rng = random.Random(args.seed + 2)
    fit_values = rng.sample(shorts, 3000) + nonfinite
    for b in fit_values:
        for capacity in range(0, 27):
            for at in (0, 1, 2, 3, capacity, capacity + 1):
                if at > 255:
                    continue
                records.append(rec_s(b, capacity, at))
                expected.append(fit_line(b, capacity, at))
                labels.append(f"shortest({b:#018x}, capacity {capacity}, at {at})")
    n_fit = len(records) - n_p - n_s
    ties = sum(1 for positive, s, e in hard if 0 < e <= 308 and is_tie(s, e))
    print(f"hard cases: {len(hard)} from_parts records, {ties} of them exact rounding ties "
          f"in the product", flush=True)
    print(f"corpus: {n_p} from_parts records ({oor} NumberOutOfRange, {zero} zeros, "
          f"{sub} subnormals), {n_s} shortest records ({len(nonfinite)} non-finite), "
          f"{n_fit} fit records; oracle {time.time() - t:.0f} s", flush=True)

    t = time.time()
    got = run_native(binary, records)
    print(f"native run: {time.time() - t:.0f} s", flush=True)
    errors = [(l, w, g) for l, w, g in zip(labels, expected, got, strict=True) if w != g]
    if errors:
        print(f"native: {len(errors)} differences", file=sys.stderr)
        for l, w, g in errors[:40]:
            print(f"  {l}: expected {w!r}, got {g!r}", file=sys.stderr)
        raise SystemExit(1)
    print(f"native: {len(records)} records agree, 0 differences "
          f"({n_p} from_parts + {n_s} shortest + {n_fit} fit)", flush=True)

    if args.zmij_model:
        sys.path.insert(0, str(HERE))
        import zmij_model
        t = time.time()
        bad = 0
        pool = shorts + [int(w.split()[0], 16) for w in expected[:n_p]]
        for b in pool:
            if (b >> 52) & 0x7FF == 0x7FF:
                continue
            if zmij_model.zmij_format(b) != zmij_text(b):
                bad += 1
                if bad <= 20:
                    print(f"  zmij model {b:#018x}: {zmij_model.zmij_format(b)!r} vs {zmij_text(b)!r}")
        print(f"zmij model: {len(pool)} values, {bad} differences from the repr oracle "
              f"({time.time() - t:.0f} s)")
        if bad:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
