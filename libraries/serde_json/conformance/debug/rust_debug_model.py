"""Rust 1.99.1 `impl Debug for str` decision, transcribed for the json_debug module.

Reads the installed rust-src (read only, nothing is built):

* core/src/unicode/unicode_data.rs: the SHORT_OFFSET_RUNS / OFFSETS tables of
  `cf`, `cn_planes_0_3`, `default_ignorable_code_point`, `grapheme_extend`
  (and each module's `(c as u32) >= 0x..` gate in `lookup`), WHITESPACE_MAP
  of `white_space`. The tables are parsed from the file, not copied.
* `skip_search` (unicode_data.rs 93-146) and `slice::binary_search_by`
  (slice/mod.rs 2984-3031) are transcribed line by line below.
* The predicates of char/methods.rs (is_control 1120, is_private_use 1147,
  is_format_control 1179, is_assigned 1221, is_default_ignorable 1266,
  is_grapheme_extender 1280, is_whitespace 1087) and `escape_debug_ext`
  (478-505) with the arguments `Debug for str` passes (fmt/mod.rs 2943:
  grapheme extenders escaped, single quote not, double quote escaped).
* The escape texts: escape.rs `backslash` (two chars) and `escape_unicode`
  (`\\u{` + lowercase hex without leading zeros + `}`).

Commands:
  python3.12 -I rust_debug_model.py              self-checks, prints the range table size
  python3.12 -I rust_debug_model.py --emit F     rewrites the GENERATED block of F (json_debug.mkt)
  python3.12 -I rust_debug_model.py --unicodedata  also compares with Python's unicodedata (informational)
"""
import argparse
import re
import sys
from pathlib import Path

RUST_LIB = Path("/Users/takemiyamakoto/.rustup/toolchains/1.99.1-aarch64-apple-darwin/"
                "lib/rustlib/src/rust/library")
MAX_CHAR = 0x10FFFF


def is_scalar(c):
    return 0 <= c <= MAX_CHAR and not (0xD800 <= c <= 0xDFFF)


# --- parsing unicode_data.rs ----------------------------------------------------

def _module_text(src, name):
    m = re.search(r"pub mod %s \{\n(.*?)\n\}\n" % re.escape(name), src, re.S)
    if not m:
        raise SystemExit(f"module {name} not found in unicode_data.rs")
    return m.group(1)


def _array_body(text, static_name):
    m = re.search(r"static %s: \[[^\]]+\] = \[(.*?)\];" % re.escape(static_name), text, re.S)
    if not m:
        raise SystemExit(f"static {static_name} not found")
    return m.group(1)


class SkipTable:
    """One `skip_search` property: SHORT_OFFSET_RUNS headers, OFFSETS, and the
    lower bound tested in `lookup` before `lookup_slow`."""

    def __init__(self, src, name):
        text = _module_text(src, name)
        runs_body = _array_body(text, "SHORT_OFFSET_RUNS")
        decl = re.search(r"static SHORT_OFFSET_RUNS: \[ShortOffsetRunHeader; (\d+)\]", text)
        pairs = re.findall(r"ShortOffsetRunHeader::new\((\d+),\s*(\d+)\)", runs_body)
        self.runs = []
        for a, b in pairs:
            start_index, prefix_sum = int(a), int(b)
            # ShortOffsetRunHeader::new asserts
            assert start_index < (1 << 11) and prefix_sum < (1 << 21), (name, a, b)
            self.runs.append((start_index << 21) | prefix_sum)
        assert len(self.runs) == int(decl.group(1)), name
        off_decl = re.search(r"static OFFSETS: \[u8; (\d+)\]", text)
        self.offsets = [int(x) for x in re.findall(r"\d+", _array_body(text, "OFFSETS"))]
        assert len(self.offsets) == int(off_decl.group(1)), name
        assert all(0 <= x <= 255 for x in self.offsets)
        gate = re.search(r"pub fn lookup\(c: char\) -> bool \{\s*debug_assert!\(!c\.is_ascii\(\)\);\s*"
                         r"\(c as u32\) >= (0x[0-9a-f]+) && lookup_slow\(c\)\s*\}", text)
        if not gate:
            raise SystemExit(f"lookup gate of {name} has an unexpected shape")
        self.gate = int(gate.group(1), 16)
        # The const block in lookup_slow.
        assert self.runs[-1] > MAX_CHAR, name
        assert all((h >> 21) < len(self.offsets) for h in self.runs), name
        self.name = name

    def lookup(self, c):
        """`<module>::lookup(c)` for a non-ASCII char."""
        return c >= self.gate and skip_search(c, self.runs, self.offsets)


def binary_search_by(xs, f):
    """core slice::binary_search_by (1.99.1), returning ('Ok', i) or ('Err', i)."""
    size = len(xs)
    if size == 0:
        return ("Err", 0)
    base = 0
    while size > 1:
        half = size // 2
        mid = base + half
        cmp = f(xs[mid])
        base = base if cmp > 0 else mid  # select_unpredictable(cmp == Greater, base, mid)
        size -= half
    cmp = f(xs[base])
    if cmp == 0:
        return ("Ok", base)
    return ("Err", base + (1 if cmp < 0 else 0))


def _cmp(a, b):
    return (a > b) - (a < b)


def skip_search(needle, short_offset_runs, offsets):
    """unicode_data.rs `skip_search` (u32 arithmetic, wrapping `<<`)."""
    key = (needle << 11) & 0xFFFFFFFF
    kind, idx = binary_search_by(short_offset_runs, lambda h: _cmp((h << 11) & 0xFFFFFFFF, key))
    last_idx = idx + 1 if kind == "Ok" else idx
    assert last_idx < len(short_offset_runs)  # intrinsics::assume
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
    def __init__(self, src):
        text = _module_text(src, "white_space")
        self.map = [int(x) for x in re.findall(r"\d+", _array_body(text, "WHITESPACE_MAP"))]
        assert len(self.map) == 256
        # The match in lookup, checked against the source text before relying on it.
        expected = ("match c as u32 >> 8 {\n"
                    "            0 => WHITESPACE_MAP[c as usize & 0xff] & 1 != 0,\n"
                    "            22 => c as u32 == 0x1680,\n"
                    "            32 => WHITESPACE_MAP[c as usize & 0xff] & 2 != 0,\n"
                    "            48 => c as u32 == 0x3000,\n"
                    "            _ => false,\n"
                    "        }")
        if expected not in text:
            raise SystemExit("white_space::lookup has an unexpected shape")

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
    def __init__(self, rust_lib=RUST_LIB):
        self.rust_lib = Path(rust_lib)
        src = (self.rust_lib / "core/src/unicode/unicode_data.rs").read_text()
        ver = re.search(r"pub const UNICODE_VERSION: \(u8, u8, u8\) = \((\d+), (\d+), (\d+)\);", src)
        self.unicode_version = tuple(int(x) for x in ver.groups())
        self.cf = SkipTable(src, "cf")
        self.cn = SkipTable(src, "cn_planes_0_3")
        self.di = SkipTable(src, "default_ignorable_code_point")
        self.ge = SkipTable(src, "grapheme_extend")
        self.ws = WhiteSpace(src)
        self._check_sources()

    def _check_sources(self):
        """Fail loudly if the Rust functions transcribed below have changed shape."""
        core = self.rust_lib / "core/src"
        methods = (core / "char/methods.rs").read_text()
        for needle in [
            "'\\\"' if args.escape_double_quote => EscapeDebug::backslash(ascii::Char::QuotationMark),",
            "'\\'' if args.escape_single_quote => EscapeDebug::backslash(ascii::Char::Apostrophe),",
            "'\\\\' => EscapeDebug::backslash(ascii::Char::ReverseSolidus),",
            "'\\n' => EscapeDebug::backslash(ascii::Char::SmallN),",
            "'\\t' => EscapeDebug::backslash(ascii::Char::SmallT),",
            "'\\r' => EscapeDebug::backslash(ascii::Char::SmallR),",
            "'\\0' => EscapeDebug::backslash(ascii::Char::Digit0),",
            "'\\x20'..='\\x7E' | '\\u{FF9E}' | '\\u{FF9F}' => EscapeDebug::printable(self),",
            "_ if self.is_control()\n                || self.is_private_use()\n"
            "                || self.is_whitespace()\n"
            "                || args.escape_grapheme_extender && self.is_grapheme_extender()\n"
            "                || self.is_default_ignorable()\n"
            "                || self.is_format_control()\n"
            "                || !self.is_assigned() =>",
            "' ' | '\\x09'..='\\x0d' => true,\n            '\\0'..='\\u{84}' => false,\n"
            "            _ => unicode::White_Space(self),",
            "matches!(self, '\\0'..='\\x1f' | '\\x7f'..='\\u{9f}')",
            "matches!(self, '\\u{E000}'..='\\u{F8FF}' | '\\u{F0000}'..='\\u{FFFFD}' | "
            "'\\u{100000}'..='\\u{10FFFD}')",
            "self > '\\u{AC}' && unicode::Cf(self)",
            "'\\0'..='\\u{377}' => true,\n            '\\u{378}'..='\\u{3FFFD}' => !unicode::Cn_planes_0_3(self),",
            "'\\u{E0001}'\n            | '\\u{E0020}'..='\\u{E007F}'\n            | '\\u{E0100}'..='\\u{E01EF}'\n"
            "            | '\\u{F0000}'..='\\u{FFFFD}'\n            | '\\u{100000}'..='\\u{10FFFD}' => true,\n"
            "            _ => false,",
            "self > '\\u{AC}' && unicode::Default_Ignorable_Code_Point(self)",
            "self > '\\u{02FF}' && unicode::Grapheme_Extend(self)",
        ]:
            if needle not in methods:
                raise SystemExit("char/methods.rs differs from the transcription near:\n" + needle)
        fmt = (core / "fmt/mod.rs").read_text()
        for needle in [
            "b > 0x7E || b < 0x20 || b == b'\\\\' || b == b'\"'",
            "escape_grapheme_extender: true,\n                    escape_single_quote: false,\n"
            "                    escape_double_quote: true,",
            "if esc.len() != 1 {",
        ]:
            if needle not in fmt:
                raise SystemExit("fmt/mod.rs differs from the transcription near:\n" + needle)
        esc = (core / "escape.rs").read_text()
        for needle in [
            "const HEX_DIGITS: [ascii::Char; 16] = *b\"0123456789abcdef\".as_ascii().unwrap();",
            "let start = (c | 1).leading_zeros() as usize / 4 - 2;",
        ]:
            if needle not in esc:
                raise SystemExit("escape.rs differs from the transcription near:\n" + needle)
        mod_rs = (core / "unicode/mod.rs").read_text()
        for needle in [
            "unicode_data::cf::lookup as Cf;",
            "unicode_data::cn_planes_0_3::lookup as Cn_planes_0_3;",
            "unicode_data::default_ignorable_code_point::lookup as Default_Ignorable_Code_Point;",
            "unicode_data::grapheme_extend::lookup as Grapheme_Extend;",
            "unicode_data::white_space::lookup as White_Space;",
        ]:
            if needle not in mod_rs:
                raise SystemExit("unicode/mod.rs differs near:\n" + needle)

    # char/methods.rs predicates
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
    """escape.rs `escape_unicode::<10>` as text."""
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

def parse_test_data(rust_lib, name):
    text = (Path(rust_lib) / "coretests/tests/unicode/test_data.rs").read_text()
    m = re.search(r"pub\(super\) static %s: &\[RangeInclusive<char>; (\d+)\] = &\[(.*?)\];" % name, text, re.S)
    pairs = re.findall(r"'\\u\{([0-9a-f]+)\}'\.\.='\\u\{([0-9a-f]+)\}'", m.group(2))
    assert len(pairs) == int(m.group(1)), name
    return [(int(a, 16), int(b, 16)) for a, b in pairs]


def check_against_test_data(model):
    """coretests/tests/unicode.rs `test_boolean_property`: every char from U+0080
    to char::MAX against the generator's uncompressed range lists."""
    report = []
    for prop, table in [("CF", model.cf), ("CN_PLANES_0_3", model.cn),
                        ("DEFAULT_IGNORABLE_CODE_POINT", model.di),
                        ("GRAPHEME_EXTEND", model.ge), ("WHITE_SPACE", model.ws)]:
        ranges = parse_test_data(model.rust_lib, prop)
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
    # coretests/tests/char.rs test_escape_debug (char::escape_debug = ESCAPE_ALL)
    ("\n", "\\n"), ("\r", "\\r"), ("'", "\\'"), ('"', '\\"'), (" ", " "), ("a", "a"),
    ("~", "~"), ("\u00e9", "\u00e9"), ("\u6587", "\u6587"), ("\x00", "\\0"),
    ("\x1f", "\\u{1f}"), ("\x7f", "\\u{7f}"), ("\u0080", "\\u{80}"), ("\u00ff", "\u00ff"),
    ("\u011b", "\u011b"), ("\U0001d4b6", "\U0001d4b6"), ("\u0301", "\\u{301}"),
    ("\u200b", "\\u{200b}"), ("\ue000", "\\u{e000}"), ("\U00100000", "\\u{100000}"),
    ("\uff9e", "\uff9e"), ("\uff9f", "\uff9f"),
]

# alloctests/tests/fmt.rs 71-74: format!("{:?}", s) for str
RUST_TEST_CASES_STR_DEBUG = [
    ("true", '"true"'),
    ("foo\nbar", '"foo\\nbar"'),
    ("foo\n\"bar\"\r\n'baz'\t\\qux\\", r'''"foo\n\"bar\"\r\n'baz'\t\\qux\\"'''),
    ("foo\0bar\x01baz\u007fq\u0075x", r'"foo\0bar\u{1}baz\u{7f}qux"'),
]

# alloctests/tests/str.rs test_escape_debug (str::escape_debug: ESCAPE_ALL for the
# first char, then grapheme extenders and quotes handled by CharEscapeDebugContinue)
RUST_TEST_CASES_STR_ESCAPE_DEBUG = [
    ("abc", "abc"), ("a c", "a c"), ("\u00e9\u00e8\u00ea", "\u00e9\u00e8\u00ea"),
    ("\0\r\n\t", "\\0\\r\\n\\t"), ("'\"\\", "\\'\\\"\\\\"),
    ("\u007f\u00ff", "\\u{7f}\u00ff"), ("\u0100\uffff", "\u0100\\u{ffff}"),
    ("\U00010000\U0010ffff", "\U00010000\\u{10ffff}"), ("ab\u200b", "ab\\u{200b}"),
    ("\U0010d4ea\r", "\\u{10d4ea}\\r"),
    ("\u0301a\u0301b\u00e9\ue000", "\\u{301}a\u0301b\u00e9\\u{e000}"),
]


def str_escape_debug(model, s):
    """core str::escape_debug (str/mod.rs 3158): the first char with ESCAPE_ALL,
    the rest with CharEscapeDebugContinue."""
    core = (model.rust_lib / "core/src/str/mod.rs").read_text()
    m = re.search(r"struct CharEscapeDebugContinue.*?escape_debug_ext\(EscapeDebugExtArgs \{(.*?)\}\)", core, re.S)
    args = dict(re.findall(r"(\w+): (true|false)", m.group(1)))
    cont = {k: v == "true" for k, v in args.items()}
    out = []
    for i, ch in enumerate(s):
        if i == 0:
            out.append(esc_text(model, ord(ch), escape_grapheme_extender=True,
                                escape_single_quote=True, escape_double_quote=True))
        else:
            out.append(esc_text(model, ord(ch), **cont))
    return "".join(out)


def check_rust_test_cases(model, str_debug):
    results = []
    bad = 0
    for s, want in RUST_TEST_CASES_CHAR:
        got = esc_text(model, ord(s), escape_grapheme_extender=True, escape_single_quote=True,
                       escape_double_quote=True)
        results.append(("char::escape_debug", s, want, got))
        bad += got != want
    for s, want in RUST_TEST_CASES_STR_DEBUG:
        got = str_debug(s)
        results.append(("format!(\"{:?}\", str)", s, want, got))
        bad += got != want
    for s, want in RUST_TEST_CASES_STR_ESCAPE_DEBUG:
        got = str_escape_debug(model, s)
        results.append(("str::escape_debug", s, want, got))
        bad += got != want
    return results, bad


def str_debug_simple(model, s):
    """Per-char form of `impl Debug for str` (the reference loop lives in compare_debug.py)."""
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
             f"// `impl Debug for str` writes as \\u{{..}}, as {len(ranges)} half-open ranges",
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
    ap.add_argument("--rust-lib", default=str(RUST_LIB))
    ap.add_argument("--emit", help="json_debug.mkt whose GENERATED block is rewritten")
    ap.add_argument("--ranges", help="write the ranges as text (one 'start end' hex pair per line)")
    ap.add_argument("--unicodedata", action="store_true",
                    help="compare with Python's unicodedata (an older Unicode; informational)")
    args = ap.parse_args()
    MODEL = Model(args.rust_lib)
    m = MODEL
    print(f"Unicode version in unicode_data.rs: {m.unicode_version}")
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
        print(f"  rough category rule vs Rust: {diff_new} differ because Python 15.0 has them "
              f"unassigned and Rust 17.0 does not escape them; {high} differences at U+40000 or above")
        for (cat, rs, ge, di), cs in sorted(other.items()):
            print(f"  {len(cs)} with Python category {cat}, Rust escapes={rs}, "
                  f"Grapheme_Extend={ge}, Default_Ignorable={di}: "
                  + " ".join(f"U+{c:04X}" for c in cs[:8]) + (" ..." if len(cs) > 8 else ""))


if __name__ == "__main__":
    main()
