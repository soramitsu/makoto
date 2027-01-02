"""Offline reference for the Rust 1.99.1 string debug format.

The Unicode 17.0.0 fixtures preserve two independent representations.
unicode_17_tables.json holds the lookup gates, short offset runs, offsets
and whitespace map from the standard library. Its continuation flags
control escaping of grapheme extenders, single quotes and double quotes
after the first character in the string escape tests.
unicode_17_test_data.json holds the separate inclusive ranges from
the upstream Unicode tests. Run this script to compare their membership
with the compressed lookups for every non-ASCII scalar.

  python3.12 -I rust_debug_model.py
  python3.12 -I rust_debug_model.py --emit F
  python3.12 -I rust_debug_model.py --unicodedata
"""
import argparse
import hashlib
import json
from pathlib import Path

TABLES_SHA256 = "4a6ac2c44bd81b08b6998135a698c5dcf24f468b8cc050d9559ae1e75de9f956"
TEST_DATA_SHA256 = "0076688928dc99fe1985a20dc269d8511e791d3bba218b8cc9178cd21850b8f6"
MAX_CHAR = 0x10FFFF


def is_scalar(c):
    return 0 <= c <= MAX_CHAR and not (0xD800 <= c <= 0xDFFF)


def fixture(name, digest):
    data = Path(__file__).with_name(name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"{name} differs from the Unicode 17.0.0 recording")
    return json.loads(data)


class SkipTable:
    """Repack the original (start index, prefix sum) pairs into 32-bit words."""

    def __init__(self, tables, name, run_count, offset_count):
        table = tables[name]
        self.runs = []
        for start_index, prefix_sum in table["runs"]:
            assert 0 <= start_index < (1 << 11) and 0 <= prefix_sum < (1 << 21), name
            self.runs.append((start_index << 21) | prefix_sum)
        assert len(self.runs) == run_count, name
        self.offsets = table["offsets"]
        assert len(self.offsets) == offset_count, name
        assert all(0 <= x <= 255 for x in self.offsets)
        self.gate = table["gate"]
        assert self.runs[-1] > MAX_CHAR, name
        assert all((h >> 21) < len(self.offsets) for h in self.runs), name
        self.name = name

    def lookup(self, c):
        return c >= self.gate and skip_search(c, self.runs, self.offsets)


def binary_search_by(xs, f):
    size = len(xs)
    if size == 0:
        return ("Err", 0)
    base = 0
    while size > 1:
        half = size // 2
        mid = base + half
        cmp = f(xs[mid])
        base = base if cmp > 0 else mid
        size -= half
    cmp = f(xs[base])
    if cmp == 0:
        return ("Ok", base)
    return ("Err", base + (1 if cmp < 0 else 0))


def _cmp(a, b):
    return (a > b) - (a < b)


def skip_search(needle, short_offset_runs, offsets):
    key = (needle << 11) & 0xFFFFFFFF
    kind, idx = binary_search_by(short_offset_runs, lambda h: _cmp((h << 11) & 0xFFFFFFFF, key))
    last_idx = idx + 1 if kind == "Ok" else idx
    assert last_idx < len(short_offset_runs)
    offset_idx = short_offset_runs[last_idx] >> 21
    if last_idx + 1 < len(short_offset_runs):
        length = (short_offset_runs[last_idx + 1] >> 21) - offset_idx
    else:
        length = len(offsets) - offset_idx
    prev = (short_offset_runs[last_idx - 1] & ((1 << 21) - 1)) if last_idx >= 1 else 0
    total = needle - prev
    assert total >= 0  # u32 subtraction must not underflow
    prefix_sum = 0
    for _ in range(length - 1):
        assert offset_idx < len(offsets)
        offset = offsets[offset_idx]
        prefix_sum += offset
        if prefix_sum > total:
            break
        offset_idx += 1
    return offset_idx % 2 == 1


class WhiteSpace:
    def __init__(self, tables):
        self.map = tables["white_space"]
        assert len(self.map) == 256

    def lookup(self, c):
        hi = c >> 8
        if hi == 0:
            return self.map[c & 0xFF] & 1 != 0
        if hi == 22:
            return c == 0x1680
        if hi == 32:
            return self.map[c & 0xFF] & 2 != 0
        if hi == 48:
            return c == 0x3000
        return False


class Model:
    def __init__(self):
        tables = fixture("unicode_17_tables.json", TABLES_SHA256)
        self.unicode_version = tuple(tables["version"])
        assert self.unicode_version == (17, 0, 0)
        # Element counts declared by the upstream tables.
        self.cf = SkipTable(tables, "cf", 11, 43)
        self.cn = SkipTable(tables, "cn_planes_0_3", 54, 1461)
        self.di = SkipTable(tables, "default_ignorable_code_point", 12, 35)
        self.ge = SkipTable(tables, "grapheme_extend", 33, 767)
        self.ws = WhiteSpace(tables)
        self.continuation = tables["continuation"]

    def is_control(self, c):
        return 0 <= c <= 0x1F or 0x7F <= c <= 0x9F

    def is_private_use(self, c):
        return 0xE000 <= c <= 0xF8FF or 0xF0000 <= c <= 0xFFFFD or 0x100000 <= c <= 0x10FFFD

    def is_whitespace(self, c):
        if c == 0x20 or 0x09 <= c <= 0x0D:
            return True
        if c <= 0x84:
            return False
        return self.ws.lookup(c)

    def is_format_control(self, c):
        return c > 0xAC and self.cf.lookup(c)

    def is_assigned(self, c):
        if c <= 0x377:
            return True
        if 0x378 <= c <= 0x3FFFD:
            return not self.cn.lookup(c)
        if c == 0xE0001 or 0xE0020 <= c <= 0xE007F or 0xE0100 <= c <= 0xE01EF \
                or 0xF0000 <= c <= 0xFFFFD or 0x100000 <= c <= 0x10FFFD:
            return True
        return False

    def is_default_ignorable(self, c):
        return c > 0xAC and self.di.lookup(c)

    def is_grapheme_extender(self, c):
        return c > 0x2FF and self.ge.lookup(c)

    def escape_debug_ext(self, c, escape_grapheme_extender=True, escape_single_quote=False,
                         escape_double_quote=True):
        """('backslash', letter) | ('printable', c) | ('unicode', c)."""
        if c == 0x22 and escape_double_quote:
            return ("backslash", '"')
        if c == 0x27 and escape_single_quote:
            return ("backslash", "'")
        if c == 0x5C:
            return ("backslash", "\\")
        if c == 0x0A:
            return ("backslash", "n")
        if c == 0x09:
            return ("backslash", "t")
        if c == 0x0D:
            return ("backslash", "r")
        if c == 0x00:
            return ("backslash", "0")
        if 0x20 <= c <= 0x7E or c == 0xFF9E or c == 0xFF9F:
            return ("printable", c)
        if (self.is_control(c) or self.is_private_use(c) or self.is_whitespace(c)
                or (escape_grapheme_extender and self.is_grapheme_extender(c))
                or self.is_default_ignorable(c) or self.is_format_control(c)
                or not self.is_assigned(c)):
            return ("unicode", c)
        return ("printable", c)

    def unicode_escapes(self, c):
        """Whether str Debug writes the scalar `c` as `\\u{..}`."""
        return self.escape_debug_ext(c)[0] == "unicode"


def escape_unicode_text(c):
    """Construct the Unicode escape by filling a fixed-width buffer from the right."""
    start = (32 - (c | 1).bit_length()) // 4 - 2
    out = [None] * 10
    digits = "0123456789abcdef"
    for k, shift in zip(range(3, 9), (20, 16, 12, 8, 4, 0)):
        out[k] = digits[(c >> shift) & 15]
    out[9] = "}"
    out[start] = "\\"
    out[start + 1] = "u"
    out[start + 2] = "{"
    return "".join(out[start:10])


def esc_text(model, c, **args):
    kind, v = model.escape_debug_ext(c, **args)
    if kind == "backslash":
        return "\\" + v
    if kind == "unicode":
        return escape_unicode_text(c)
    return chr(c)


def ranges_of(pred, lo=0x80, hi=MAX_CHAR):
    """Sorted disjoint inclusive ranges of scalars in [lo, hi] where pred holds
    (surrogates excluded, so a range never spans them)."""
    out = []
    start = None
    for c in range(lo, hi + 1):
        ok = is_scalar(c) and pred(c)
        if ok and start is None:
            start = c
        elif not ok and start is not None:
            out.append((start, c - 1))
            start = None
    if start is not None:
        out.append((start, hi))
    return out


def escape_ranges(model):
    return ranges_of(model.unicode_escapes)


# --- self-checks ------------------------------------------------------------------

def check_against_test_data(model):
    """Compare every scalar from U+0080 on with the upstream uncompressed ranges."""
    data = fixture("unicode_17_test_data.json", TEST_DATA_SHA256)
    report = []
    for prop, table, count in [("CF", model.cf, 21), ("CN_PLANES_0_3", model.cn, 730),
                               ("DEFAULT_IGNORABLE_CODE_POINT", model.di, 17),
                               ("GRAPHEME_EXTEND", model.ge, 383), ("WHITE_SPACE", model.ws, 8)]:
        ranges = data[prop]
        assert len(ranges) == count, prop
        inside = bytearray(MAX_CHAR + 1)
        for a, b in ranges:
            for c in range(a, b + 1):
                inside[c] = 1
        bad = 0
        n = 0
        for c in range(0x80, MAX_CHAR + 1):
            if not is_scalar(c):
                continue
            n += 1
            if bool(table.lookup(c)) != bool(inside[c]):
                bad += 1
        report.append((prop, len(ranges), n, bad))
    return report


RUST_TEST_CASES_CHAR = [
    # Upstream character escapes with all quoting rules enabled.
    ("\n", "\\n"), ("\r", "\\r"), ("'", "\\'"), ('"', '\\"'), (" ", " "), ("a", "a"),
    ("~", "~"), ("\u00e9", "\u00e9"), ("\u6587", "\u6587"), ("\x00", "\\0"),
    ("\x1f", "\\u{1f}"), ("\x7f", "\\u{7f}"), ("\u0080", "\\u{80}"), ("\u00ff", "\u00ff"),
    ("\u011b", "\u011b"), ("\U0001d4b6", "\U0001d4b6"), ("\u0301", "\\u{301}"),
    ("\u200b", "\\u{200b}"), ("\ue000", "\\u{e000}"), ("\U00100000", "\\u{100000}"),
    ("\uff9e", "\uff9e"), ("\uff9f", "\uff9f"),
]

# Known string debug output from the allocation library formatting tests.
RUST_TEST_CASES_STR_DEBUG = [
    ("true", '"true"'),
    ("foo\nbar", '"foo\\nbar"'),
    ("foo\n\"bar\"\r\n'baz'\t\\qux\\", r'''"foo\n\"bar\"\r\n'baz'\t\\qux\\"'''),
    ("foo\0bar\x01baz\u007fq\u0075x", r'"foo\0bar\u{1}baz\u{7f}qux"'),
]

# String escapes apply a different rule to extenders after the first scalar.
RUST_TEST_CASES_STR_ESCAPE_DEBUG = [
    ("abc", "abc"), ("a c", "a c"), ("\u00e9\u00e8\u00ea", "\u00e9\u00e8\u00ea"),
    ("\0\r\n\t", "\\0\\r\\n\\t"), ("'\"\\", "\\'\\\"\\\\"),
    ("\u007f\u00ff", "\\u{7f}\u00ff"), ("\u0100\uffff", "\u0100\\u{ffff}"),
    ("\U00010000\U0010ffff", "\U00010000\\u{10ffff}"), ("ab\u200b", "ab\\u{200b}"),
    ("\U0010d4ea\r", "\\u{10d4ea}\\r"),
    ("\u0301a\u0301b\u00e9\ue000", "\\u{301}a\u0301b\u00e9\\u{e000}"),
]


def str_escape_debug(model, s):
    """Use all escapes at the start and the recorded continuation flags thereafter."""
    extender, single, double = model.continuation
    out = []
    for i, ch in enumerate(s):
        if i == 0:
            out.append(esc_text(model, ord(ch), escape_grapheme_extender=True,
                                escape_single_quote=True, escape_double_quote=True))
        else:
            out.append(esc_text(model, ord(ch), escape_grapheme_extender=bool(extender),
                                escape_single_quote=bool(single), escape_double_quote=bool(double)))
    return "".join(out)


def check_rust_test_cases(model, str_debug):
    results = []
    bad = 0
    for s, want in RUST_TEST_CASES_CHAR:
        got = esc_text(model, ord(s), escape_grapheme_extender=True, escape_single_quote=True,
                       escape_double_quote=True)
        results.append(("character escapes", s, want, got))
        bad += got != want
    for s, want in RUST_TEST_CASES_STR_DEBUG:
        got = str_debug(s)
        results.append(("string formatting", s, want, got))
        bad += got != want
    for s, want in RUST_TEST_CASES_STR_ESCAPE_DEBUG:
        got = str_escape_debug(model, s)
        results.append(("string escapes", s, want, got))
        bad += got != want
    return results, bad


def str_debug_simple(model, s):
    """Per-character formatting. The byte loop lives in compare_debug.py."""
    out = ['"']
    for ch in s:
        c = ord(ch)
        kind, v = model.escape_debug_ext(c)
        out.append("\\" + v if kind == "backslash" else escape_unicode_text(c) if kind == "unicode" else ch)
    out.append('"')
    return "".join(out)


# --- emitting the Makoto table ------------------------------------------------------

def emit_block(ranges):
    bounds = []
    for a, b in ranges:
        bounds.append(a)
        bounds.append(b + 1)
    lines = ["// BEGIN GENERATED by conformance/debug/rust_debug_model.py --emit (do not edit)",
             f"// Rust 1.99.1 (Unicode {'.'.join(map(str, MODEL.unicode_version))}): the non-ASCII scalars",
             f"// String debug formatting writes as \\u{{..}}, as {len(ranges)} half-open ranges",
             "// [BOUNDS[2k], BOUNDS[2k+1]); surrogates are never inside a range.",
             f"const BOUND_COUNT: usize = {len(bounds)};",
             f"const BOUNDS: [u32; {len(bounds)}] = ["]
    row = []
    for v in bounds:
        row.append(f"0x{v:x},")
        if len(" ".join(row)) > 88:
            lines.append("    " + " ".join(row[:-1]))
            row = [row[-1]]
    if row:
        lines.append("    " + " ".join(row))
    lines.append("];")
    lines.append("// END GENERATED")
    return "\n".join(lines)


def emit(path, ranges):
    p = Path(path)
    text = p.read_text()
    begin = text.index("// BEGIN GENERATED")
    end = text.index("// END GENERATED") + len("// END GENERATED")
    p.write_text(text[:begin] + emit_block(ranges) + text[end:])


MODEL = None


def main():
    global MODEL
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--emit", help="json_debug.mkt whose GENERATED block is rewritten")
    ap.add_argument("--ranges", help="write the ranges as text (one 'start end' hex pair per line)")
    ap.add_argument("--unicodedata", action="store_true",
                    help="compare with the Unicode database in Python (informational)")
    args = ap.parse_args()
    MODEL = Model()
    m = MODEL
    print(f"Recorded Unicode version: {m.unicode_version}")
    for prop, n_ranges, n, bad in check_against_test_data(m):
        print(f"test_data {prop}: {n_ranges} ranges, {n} scalars U+0080..U+10FFFF, {bad} differences")
        if bad:
            raise SystemExit(1)
    results, bad = check_rust_test_cases(m, lambda s: str_debug_simple(m, s))
    print(f"Rust test expectations: {len(results)} compared, {bad} differences")
    for kind, s, want, got in results:
        if want != got:
            print(f"  {kind} {s!r}: want {want!r} got {got!r}")
    if bad:
        raise SystemExit(1)
    ranges = escape_ranges(m)
    count = sum(b - a + 1 for a, b in ranges)
    print(f"escaping non-ASCII scalars: {count} in {len(ranges)} ranges "
          f"(U+{ranges[0][0]:04X}..U+{ranges[-1][1]:04X}); BOUNDS has {2 * len(ranges)} entries")
    if args.ranges:
        Path(args.ranges).write_text("".join(f"{a:x} {b:x}\n" for a, b in ranges))
    if args.emit:
        emit(args.emit, ranges)
        print(f"emitted into {args.emit}")
    if args.unicodedata:
        import unicodedata
        print(f"Python unicodedata version {unicodedata.unidata_version}")
        # A rough rule from general categories alone (Cc Co Cf Cn Zs Zl Zp Mn Me
        # escape), so differences are expected where Rust uses a property that
        # is not a category (Grapheme_Extend includes some Mc and Lo,
        # Default_Ignorable some Lo) and where Unicode 15 and 17 differ.
        diff_new = 0
        other = {}
        high = 0
        for c in range(0x80, MAX_CHAR + 1):
            if not is_scalar(c):
                continue
            cat = unicodedata.category(chr(c))
            py = (cat in ("Cc", "Co", "Cf", "Cn", "Zs", "Zl", "Zp", "Mn", "Me")) and c not in (0xFF9E, 0xFF9F)
            rs = m.unicode_escapes(c)
            if py != rs:
                if c >= 0x40000:
                    high += 1
                if cat == "Cn" and not rs:
                    diff_new += 1
                else:
                    key = (cat, rs, m.is_grapheme_extender(c), m.is_default_ignorable(c))
                    other.setdefault(key, []).append(c)
        print(f"  rough category rule: {diff_new} unassigned in Python {unicodedata.unidata_version} "
              f"print literally in the reference, {high} differences at U+40000 or above")
        for (cat, rs, ge, di), cs in sorted(other.items()):
            print(f"  {len(cs)} with Python category {cat}, Rust escapes={rs}, "
                  f"Grapheme_Extend={ge}, Default_Ignorable={di}: "
                  + " ".join(f"U+{c:04X}" for c in cs[:8]) + (" ..." if len(cs) > 8 else ""))


if __name__ == "__main__":
    main()
