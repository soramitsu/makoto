"""Tables and a line-by-line Python model of zmij 1.0.23's scalar f64 path.

zmij 1.0.23 (~/.cargo/registry/src/index.crates.io-*/zmij-1.0.23/src/lib.rs)
is what serde_json 1.0.151 uses to print a float in an error message. This
file:

* rebuilds zmij's 618-entry table of 128-bit power-of-ten significands the
  way zmij's `Pow10SignificandTable::compute` does (Dougall Johnson's method
  with POW10_MINOR, POW10_MAJOR and POW10_FIXUPS, copied from lib.rs), and
  checks every entry against the exact floor of 10^k normalised to 128 bits;
* checks the ranges the Makoto port guards at run time (decimal exponent,
  table index, shift amounts, integral size);
* models `to_decimal` and `write` (scalar path, ExpStringTable layout) so
  `compare_float.py --zmij-model` can tell a zmij quirk from a port bug.

`python3.12 -I zmij_model.py --emit FILE` rewrites the generated table block
between the `BEGIN GENERATED` / `END GENERATED` markers of FILE
(../../target/float_dev/src/json_float.mkt).
"""
import sys
from fractions import Fraction
from pathlib import Path

POW10_MINOR = [
    0x8000000000000000, 0xa000000000000000, 0xc800000000000000,
    0xfa00000000000000, 0x9c40000000000000, 0xc350000000000000,
    0xf424000000000000, 0x9896800000000000, 0xbebc200000000000,
    0xee6b280000000000, 0x9502f90000000000, 0xba43b74000000000,
    0xe8d4a51000000000, 0x9184e72a00000000, 0xb5e620f480000000,
    0xe35fa931a0000000, 0x8e1bc9bf04000000, 0xb1a2bc2ec5000000,
    0xde0b6b3a76400000, 0x8ac7230489e80000, 0xad78ebc5ac620000,
    0xd8d726b7177a8000, 0x878678326eac9000, 0xa968163f0a57b400,
    0xd3c21bcecceda100, 0x84595161401484a0, 0xa56fa5b99019a5c8,
    0xcecb8f27f4200f3a,
]

POW10_MAJOR = [
    (0xaf8e5410288e1b6f, 0x07ecf0ae5ee44dda),
    (0xb1442798f49ffb4a, 0x99cd11cfdf41779d),
    (0xb2fe3f0b8599ef07, 0x861fa7e6dcb4aa15),
    (0xb4bca50b065abe63, 0x0fed077a756b53aa),
    (0xb67f6455292cbf08, 0x1a3bc84c17b1d543),
    (0xb84687c269ef3bfb, 0x3d5d514f40eea742),
    (0xba121a4650e4ddeb, 0x92f34d62616ce413),
    (0xbbe226efb628afea, 0x890489f70a55368c),
    (0xbdb6b8e905cb600f, 0x5400e987bbc1c921),
    (0xbf8fdb78849a5f96, 0xde98520472bdd034),
    (0xc16d9a0095928a27, 0x75b7053c0f178294),
    (0xc350000000000000, 0x0000000000000000),
    (0xc5371912364ce305, 0x6c28000000000000),
    (0xc722f0ef9d80aad6, 0x424d3ad2b7b97ef6),
    (0xc913936dd571c84c, 0x03bc3a19cd1e38ea),
    (0xcb090c8001ab551c, 0x5cadf5bfd3072cc6),
    (0xcd036837130890a1, 0x36dba887c37a8c10),
    (0xcf02b2c21207ef2e, 0x94f967e45e03f4bc),
    (0xd106f86e69d785c7, 0xe13336d701beba52),
    (0xd31045a8341ca07c, 0x1ede48111209a051),
    (0xd51ea6fa85785631, 0x552a74227f3ea566),
    (0xd732290fbacaf133, 0xa97c177947ad4096),
    (0xd94ad8b1c7380874, 0x18375281ae7822bc),
]

POW10_FIXUPS = [
    0x0a4e363f, 0x00001840, 0x00006400, 0x24200040, 0x00000000,
    0x0c000000, 0x82c81380, 0x5e4ce01f, 0xd730f60f, 0x0000001b,
    0x00000000, 0xcdf7fffc, 0x6e8201d8, 0x40cd3fd1, 0xdb642501,
    0x00000d0d, 0x14042400, 0x53713840, 0x11781db4, 0x00000000,
]

M64 = (1 << 64) - 1
NUM_POW10S = 618
DEC_EXP_MIN = -293
EXTRA_SHIFT = 6
THRESHOLD = 10**15
BIASED_HALF = (1 << 63) + 6


def compute(i):
    """zmij Pow10SignificandTable::compute(i), transliterated."""
    m = POW10_MINOR[(i + 10) % 28]
    h_hi, h_lo = POW10_MAJOR[(i + 10) // 28]
    h1 = (h_lo * m) >> 64
    c0 = (h_lo * m) & M64
    c1 = (h1 + h_hi * m) & M64
    c2 = int(c1 < h1) + ((h_hi * m) >> 64)
    if c2 >> 63:
        hi, lo = c2, c1
    else:
        hi = ((c2 << 1) | (c1 >> 63)) & M64
        lo = ((c1 << 1) | (c0 >> 63)) & M64
    lo -= (POW10_FIXUPS[i >> 5] >> (i & 31)) & 1
    assert 0 <= lo <= M64
    return hi, lo


def exact_floor(k):
    """floor(10^k * 2^s) with s chosen so the result has exactly 128 bits."""
    v = Fraction(10) ** k
    s = 127 - (v.numerator.bit_length() - v.denominator.bit_length())
    while True:
        x = v * Fraction(2) ** s if s >= 0 else v / Fraction(2) ** (-s)
        f = x.numerator // x.denominator
        if f >= 1 << 128:
            s -= 1
        elif f < 1 << 127:
            s += 1
        else:
            return f


def table():
    rows = []
    for i in range(NUM_POW10S):
        hi, lo = compute(i)
        exact = exact_floor(DEC_EXP_MIN + i)
        assert (hi << 64) | lo == exact, (i, hex(hi), hex(lo), hex(exact))
        rows.append((hi, lo))
    return rows


TABLE = table()


def asr(x, n):
    return x >> n  # Python >> on negative ints is arithmetic (floor)


def compute_dec_exp(bin_exp, regular):
    return asr(bin_exp * 315653 - (0 if regular else 131072), 20)


def compute_dec_exp_apple(bin_exp):
    # umul128_hi64(bin_exp as u64, 78913 << 46) as i32
    u = bin_exp & M64
    hi = (u * (78913 << 46)) >> 64
    v = hi & 0xFFFFFFFF
    return v - (1 << 32) if v >= 1 << 31 else v


def compute_exp_shift(bin_exp, dec_exp):
    pow10_bin_exp = asr(-dec_exp * 217707, 16)
    return (bin_exp + pow10_bin_exp + 1) & 0xFF


def pow10(dec_exp):
    i = dec_exp - DEC_EXP_MIN
    assert 0 <= i < NUM_POW10S, dec_exp
    return TABLE[i]


def umul192_hi128(x_hi, x_lo, y):
    p = x_hi * y
    lo = ((p & M64) + ((x_lo * y) >> 64)) & M64
    hi = (p >> 64) + int(lo < (p & M64))
    return hi & M64, lo


STATS = {}


def note(name, v):
    lo, hi = STATS.get(name, (v, v))
    STATS[name] = (min(lo, v), max(hi, v))


def to_decimal(bin_sig, raw_exp, regular):
    bin_exp = raw_exp - 1075
    if not regular:
        dec_exp = compute_dec_exp(bin_exp, False)
        shift = (compute_exp_shift(bin_exp, dec_exp + 1) + EXTRA_SHIFT) & 0xFF
        note("irregular shift", shift)
        note("irregular index", -dec_exp - 1 - DEC_EXP_MIN)
        p_hi_, p_lo_ = pow10(-dec_exp - 1)
        y = (bin_sig << shift) & M64
        assert y == bin_sig << shift
        hi, lo = umul192_hi128(p_hi_, p_lo_, y)
        integral = hi >> EXTRA_SHIFT
        fractional = ((hi << (64 - EXTRA_SHIFT)) & M64) | (lo >> EXTRA_SHIFT)
        assert EXTRA_SHIFT + 1 - shift >= 0
        half_ulp = p_hi_ >> (EXTRA_SHIFT + 1 - shift)
        round_up = half_ulp > M64 - fractional
        round_down = (half_ulp >> 1) > fractional
        integral += int(round_up)
        digit = (fractional * 10 + (1 << 63) - 1) >> 64
        low = ((((fractional - (half_ulp >> 1)) & M64) * 10 + M64) >> 64)
        if digit < low:
            digit = low
        note("irregular integral", integral)
        return integral, dec_exp, digit, not (round_up or round_down)
    dec_exp = compute_dec_exp(bin_exp, True)
    assert dec_exp == compute_dec_exp_apple(bin_exp)
    table_bin_exp = bin_exp
    shift = (compute_exp_shift(table_bin_exp, dec_exp + 1) + EXTRA_SHIFT) & 0xFF
    note("regular shift", shift)
    note("regular index", -dec_exp - 1 - DEC_EXP_MIN)
    even = 1 - (bin_sig & 1)
    p_hi_, p_lo_ = pow10(-dec_exp - 1)
    y = (bin_sig << shift) & M64
    assert y == bin_sig << shift
    hi, lo = umul192_hi128(p_hi_, p_lo_, y)
    integral = hi >> EXTRA_SHIFT
    fractional = ((hi << (64 - EXTRA_SHIFT)) & M64) | (lo >> EXTRA_SHIFT)
    assert EXTRA_SHIFT + 1 - shift >= 0
    half_ulp = (p_hi_ >> (EXTRA_SHIFT + 1 - shift)) + even
    round_up = ((fractional + half_ulp) & M64) < fractional
    round_down = half_ulp > fractional
    integral += int(round_up)
    digit = (fractional * 10 + BIASED_HALF) >> 64
    if fractional == 1 << 62:
        digit = 2
    note("regular integral", integral)
    return integral, dec_exp, digit, not (round_up or round_down)


FIXED = range(-5, 16)


def digits_of(bits):
    """(sign, digit string, E) as zmij lays them out, or None for zero."""
    bin_exp = (bits >> 52) & 0x7FF
    bin_sig = bits & ((1 << 52) - 1)
    if bin_exp == 0:
        if bin_sig == 0:
            return None
        sig, exp, last, has_last = to_decimal(bin_sig, 1, True)
        dec_sig = sig * 10 + (last if has_last else 0)
        n = 0
        while dec_sig < THRESHOLD:
            dec_sig *= 10
            exp -= 1
            n += 1
        note("subnormal normalisation steps", n)
        d = dec_sig // 10
        last = dec_sig - d * 10
        sig, has_last = d, last != 0
    else:
        sig, exp, last, has_last = to_decimal(bin_sig | (1 << 52), bin_exp, bin_sig != 0)
    has_extra = sig >= THRESHOLD
    assert sig < 10**16, sig
    assert sig >= 10**14, sig
    dec_exp = exp + 17 - 2 + int(has_extra)
    padded = "%016d" % sig
    if has_last:
        assert 0 <= last <= 9
        text = padded + chr(48 + last)
    else:
        text = padded.rstrip("0")
    digits = text[1:] if not has_extra else text
    if not has_extra:
        assert text[0] == "0"
    # zmij writes the digits at buffer + has_extra; the first significant one
    # is always at buffer[1].
    return digits, dec_exp


def layout(negative, digits, e):
    n = len(digits)
    sign = "-" if negative else ""
    if -5 <= e <= 15:
        if n - 1 <= e:
            return sign + digits + "0" * (e + 1 - n) + ".0"
        if e >= 0:
            return sign + digits[: e + 1] + "." + digits[e + 1:]
        return sign + "0." + "0" * (-e - 1) + digits
    mant = digits[0] + ("." + digits[1:] if n > 1 else "")
    return sign + mant + "e" + ("+" if e >= 0 else "-") + str(abs(e))


def zmij_format(bits):
    negative = bits >> 63 == 1
    r = digits_of(bits & ((1 << 63) - 1))
    if r is None:
        return ("-" if negative else "") + "0.0"
    digits, e = r
    return layout(negative, digits, e)


def serde_pow10_bits():
    """serde_json 1.0.151 de.rs POW10[k] = the Rust literal 1e{k}: the
    correctly rounded double, which Python's float() also produces."""
    import struct
    return [struct.unpack("<Q", struct.pack("<d", float("1e%d" % k)))[0] for k in range(309)]


def emit(path):
    lines = ["// BEGIN GENERATED by conformance/float/zmij_model.py --emit (do not edit)"]
    tables = [
        ("POW10_HI", NUM_POW10S, [row[0] for row in TABLE],
         "zmij 1.0.23 Pow10SignificandTable, high words: floor(10^k * 2^s) in 128 bits, k = i - 293."),
        ("POW10_LO", NUM_POW10S, [row[1] for row in TABLE], "The low words of the same table."),
        ("POW10_BITS", 309, serde_pow10_bits(),
         "serde_json 1.0.151 POW10[k]: the binary64 bits of the literal 1e{k}."),
    ]
    for name, n, values, doc in tables:
        lines.append(f"// {doc}")
        lines.append(f"const {name}: [u64; {n}] = [")
        vals = [f"0x{v:016x}" for v in values]
        for j in range(0, len(vals), 4):
            lines.append("    " + ", ".join(vals[j:j + 4]) + ",")
        lines.append("];")
    lines.append("// END GENERATED")
    text = path.read_text()
    a = text.index("// BEGIN GENERATED")
    b = text.index("// END GENERATED") + len("// END GENERATED")
    path.write_text(text[:a] + "\n".join(lines) + text[b:])


def ranges():
    """Exercises every binary exponent (and a few significands) and prints
    the ranges the Makoto port relies on."""
    for raw in range(0, 2047):
        for sig in (0, 1, 2, 3, (1 << 52) - 1, (1 << 51), 12345678901234):
            if raw == 0 and sig == 0:
                continue
            digits_of((raw << 52) | sig)
    for bin_exp in range(-1074, 972):
        assert compute_dec_exp(bin_exp, True) == compute_dec_exp_apple(bin_exp)
    for k, (lo, hi) in sorted(STATS.items()):
        print(f"{k}: {lo} .. {hi}")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--emit":
        emit(Path(sys.argv[2]))
    else:
        ranges()
        print("table: 618 entries equal the exact floor of 10^k (128 bits)")
