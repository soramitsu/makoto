#!/opt/homebrew/bin/python3.12
"""Generates src/ue_tables.mkt and src/ue_tables.spec.mkt from the Unicode tables of the
pinned Rust standard library (Rust 1.99.1, the toolchain in niue-core/rust-toolchain.toml
and niue-fi-core/rust-toolchain.toml; `core::char::UNICODE_VERSION` = 17.0.0).

No network: the only inputs are two files of the locally installed rust-src component,

  core/src/unicode/unicode_data.rs          the tables std runs (compressed)
  coretests/tests/unicode/test_data.rs      the same properties as explicit ranges, which
                                            std's own tests assert equal to the lookups

    /opt/homebrew/bin/python3.12 -I -B tools/gen_unicode.py [--check]

The script decodes every table of unicode_data.rs it needs, evaluates std's own lookup
algorithms on them (transcribed below with their source lines), checks each decoded property
against test_data.rs over every code point and against the counts in unicode_data.rs's
header, then writes two tables:

  PROPS   transitions `(start << 3) | flags` over U+0000..U+10FFFF, flags
            bit 0  `<str as Debug>::fmt` writes the char as `\\u{..}` (escape_debug_ext with
                   escape_grapheme_extender, for a char that is not one of the
                   backslash escapes nor in 0x20..=0x7E, U+FF9E, U+FF9F)
            bit 1  char::is_case_ignorable
            bit 2  char::is_cased
  LOWER   the singles of LOWERCASE_LUT, planes 0 and 1, as `(start << 9) | (len << 1) | parity`
          with LOWER_DELTA the i16 delta as u16 two's complement.

With --check it only verifies that the files on disk equal what it would write.
"""

import argparse
import bisect
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
RUST_SRC = os.path.expanduser(
    "~/.rustup/toolchains/1.99.1-aarch64-apple-darwin/lib/rustlib/src/rust/library")
DATA = os.path.join(RUST_SRC, "core/src/unicode/unicode_data.rs")
TEST_DATA = os.path.join(RUST_SRC, "coretests/tests/unicode/test_data.rs")
OUT_IMPL = os.path.join(PKG, "src", "ue_tables.mkt")
OUT_SPEC = os.path.join(PKG, "src", "ue_tables.spec.mkt")

MAX = 0x10FFFF


def module_text(src, name):
    m = re.search(r"pub mod %s \{(.*?)\n\}\n" % name, src, re.S)
    if not m:
        sys.exit("module %s not found" % name)
    return m.group(1)


def ints(text):
    return [int(x, 0) for x in re.findall(r"0x[0-9a-fA-F]+|\d+", text)]


def array_body(text, name):
    m = re.search(r"static %s: [^=]*= \[(.*?)\n    \];" % name, text, re.S)
    if not m:
        sys.exit("array %s not found" % name)
    return m.group(1)


def guard(text):
    m = re.search(r"\(c as u32\) >= (0x[0-9a-f]+) &&", text)
    return int(m.group(1), 16)


# ---------------------------------------------------------------------------------------
# skip_search (unicode_data.rs lines 93-145) and its tables
# ---------------------------------------------------------------------------------------


class SkipTable:
    def __init__(self, src, name):
        t = module_text(src, name)
        self.name = name
        self.guard = guard(t)
        sor = re.findall(r"ShortOffsetRunHeader::new\((\d+), (\d+)\)", array_body(t, "SHORT_OFFSET_RUNS"))
        self.sor = [(int(a) << 21) | int(b) for a, b in sor]
        self.offsets = ints(array_body(t, "OFFSETS"))

    def search(self, needle):
        """skip_search, statement by statement."""
        sor = self.sor
        key = (needle << 11) & 0xFFFFFFFF
        keys = [(h << 11) & 0xFFFFFFFF for h in sor]
        # binary_search_by_key: Ok(idx) => idx + 1, Err(idx) => idx
        idx = bisect.bisect_left(keys, key)
        if idx < len(keys) and keys[idx] == key:
            last_idx = idx + 1
        else:
            last_idx = idx
        offset_idx = sor[last_idx] >> 21
        if last_idx + 1 < len(sor):
            length = (sor[last_idx + 1] >> 21) - offset_idx
        else:
            length = len(self.offsets) - offset_idx
        prev = sor[last_idx - 1] & ((1 << 21) - 1) if last_idx >= 1 else 0
        total = needle - prev
        prefix_sum = 0
        for _ in range(length - 1):
            prefix_sum += self.offsets[offset_idx]
            if prefix_sum > total:
                break
            offset_idx += 1
        return offset_idx % 2 == 1

    def lookup(self, c):
        return c >= self.guard and self.search(c)

    def boundaries(self):
        """Every code point where the decoded runs may change (used to sample `lookup`)."""
        out = set()
        prev = 0
        for i, h in enumerate(self.sor):
            start = h >> 21
            end = (self.sor[i + 1] >> 21) if i + 1 < len(self.sor) else len(self.offsets)
            acc = prev
            for k in range(start, end):
                acc += self.offsets[k]
                if acc <= MAX + 1:
                    out.add(acc)
            prev = h & ((1 << 21) - 1)
            if prev <= MAX + 1:
                out.add(prev)
        out.add(self.guard)
        return out


# ---------------------------------------------------------------------------------------
# bitset_search (unicode_data.rs lines 19-62) and its tables
# ---------------------------------------------------------------------------------------


class BitsetTable:
    def __init__(self, src, name):
        t = module_text(src, name)
        self.name = name
        self.guard = guard(t)
        self.chunks_map = ints(array_body(t, "BITSET_CHUNKS_MAP"))
        rows = re.findall(r"\[([0-9, ]+)\]", array_body(t, "BITSET_INDEX_CHUNKS"))
        self.index_chunks = [ints(r) for r in rows]
        self.canonical = [int(x, 2) for x in re.findall(r"0b([01]+)", array_body(t, "BITSET_CANONICAL"))]
        self.mapping = [tuple(int(v) for v in p) for p in
                        re.findall(r"\((\d+), (\d+)\)", array_body(t, "BITSET_MAPPING"))]

    def search(self, needle):
        bucket_idx = needle // 64
        chunk_size = len(self.index_chunks[0])
        chunk_map_idx = bucket_idx // chunk_size
        chunk_piece = bucket_idx % chunk_size
        if chunk_map_idx < len(self.chunks_map):
            chunk_idx = self.chunks_map[chunk_map_idx]
        else:
            return False
        idx = self.index_chunks[chunk_idx][chunk_piece]
        if idx < len(self.canonical):
            word = self.canonical[idx]
        else:
            real_idx, mapping = self.mapping[idx - len(self.canonical)]
            word = self.canonical[real_idx]
            if mapping & (1 << 6):
                word = (~word) & 0xFFFFFFFFFFFFFFFF
            quantity = mapping & ((1 << 6) - 1)
            if mapping & (1 << 7):
                word >>= quantity
            else:
                word = ((word << quantity) | (word >> (64 - quantity))) & 0xFFFFFFFFFFFFFFFF \
                    if quantity else word
        return (word >> (needle % 64)) & 1 == 1

    def lookup(self, c):
        return c >= self.guard and self.search(c)

    def limit(self):
        return len(self.chunks_map) * len(self.index_chunks[0]) * 64


# ---------------------------------------------------------------------------------------
# white_space (unicode_data.rs lines 906-930)
# ---------------------------------------------------------------------------------------


class WhiteSpace:
    def __init__(self, src):
        t = module_text(src, "white_space")
        self.map = ints(array_body(t, "WHITESPACE_MAP"))
        assert len(self.map) == 256
        want = ("0 => WHITESPACE_MAP[c as usize & 0xff] & 1 != 0", "22 => c as u32 == 0x1680",
                "32 => WHITESPACE_MAP[c as usize & 0xff] & 2 != 0", "48 => c as u32 == 0x3000",
                "_ => false")
        for w in want:
            assert w in t, w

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


# ---------------------------------------------------------------------------------------
# conversions::LOWERCASE_LUT (unicode_data.rs lines 935-1046, 1148-1255)
# ---------------------------------------------------------------------------------------


def lowercase_lut(src):
    t = module_text(src, "conversions")
    m = re.search(r"static LOWERCASE_LUT: L1Lut = L1Lut \{(.*?)\n    \};", t, re.S)
    body = m.group(1)
    planes = []
    for l2 in re.findall(r"L2Lut \{(.*?)\n            \}", body, re.S):
        singles_txt = re.search(r"singles: &\[(.*?)\n                \]", l2, re.S).group(1)
        multis_txt = re.search(r"multis: &\[(.*?)\n                \]", l2, re.S).group(1)
        singles = []
        for kind, a, b, d in re.findall(
                r"\(Range::(step_by_1|step_by_2|singleton)\((0x[0-9a-f]+)(?:\.\.=(0x[0-9a-f]+))?\), (-?\d+)\)",
                singles_txt):
            start = int(a, 16)
            end = int(b, 16) if b else start
            assert end - start <= 255
            singles.append((start, end - start, kind == "step_by_2", int(d)))
        multis = [(int(p, 16), [int(x, 16) for x in o.split(", ")]) for p, o in
                  re.findall(r"\((0x[0-9a-f]+), \[([0-9a-fx, ]+)\]\)", multis_txt)]
        count = re.search(r"// (\d+) entries", singles_txt)
        planes.append((singles, multis))
    assert len(planes) == 2
    return planes


def lut_lookup(planes, c):
    """conversions::lookup, statement by statement; None when no entry applies."""
    high, low = c >> 16, c & 0xFFFF
    if high >= len(planes):
        return None
    singles, multis = planes[high]
    for (start, length, parity, delta) in singles:        # the binary search's Equal case
        if start <= low <= start + length:
            mask = 1 if parity else 0
            if low & mask == start & mask:
                return [(high << 16) | ((low + delta) & 0xFFFF), 0, 0]
            break
    for (p, outs) in multis:
        if p == low:
            return [(high << 16) | o if o else 0 for o in outs]
    return None


def to_lower(planes, c):
    if c < 0xC0:
        return [c + 32 if 0x41 <= c <= 0x5A else c, 0, 0]
    r = lut_lookup(planes, c)
    return r if r is not None else [c, 0, 0]


# ---------------------------------------------------------------------------------------
# test_data.rs
# ---------------------------------------------------------------------------------------


def test_ranges(text, name):
    m = re.search(r"static %s: &\[RangeInclusive<char>; (\d+)\] = &\[(.*?)\n\];" % name, text, re.S)
    n = int(m.group(1))
    rs = [(int(a, 16), int(b, 16)) for a, b in
          re.findall(r"'\\u\{([0-9a-f]+)\}'\.\.='\\u\{([0-9a-f]+)\}'", m.group(2))]
    assert len(rs) == n, name
    return rs


def test_to_lower(text):
    m = re.search(r"static TO_LOWER: &\[\(char, \[char; 3\]\); (\d+)\] = &\[(.*?)\n\];", text, re.S)
    n = int(m.group(1))
    lit = r"'(?:\\u\{([0-9a-f]+)\}|([ -~]))'"

    def val(g):
        return int(g[0], 16) if g[0] else ord(g[1])

    out = {}
    for t in re.findall(r"\(%s, \[%s, %s, %s\]\)" % (lit, lit, lit, lit), m.group(2)):
        out[val(t[0:2])] = [val(t[2:4]), val(t[4:6]), val(t[6:8])]
    assert len(out) == n, (len(out), n)
    return out


def in_ranges(rs, c):
    i = bisect.bisect_right(rs, (c, 0x7FFFFFFF)) - 1
    return i >= 0 and rs[i][0] <= c <= rs[i][1]


def header_counts(src):
    out = {}
    for name, cps, nr in re.findall(r"// (\w+)\s*:\s*\d+ bytes,\s*(\d+) codepoints in\s*(\d+) ranges", src):
        out[name] = (int(cps), int(nr))
    return out


# ---------------------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------------------


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    src = open(DATA, encoding="utf-8").read()
    td = open(TEST_DATA, encoding="utf-8").read()
    assert "pub const UNICODE_VERSION: (u8, u8, u8) = (17, 0, 0);" in src

    skip = {n: SkipTable(src, n) for n in ["case_ignorable", "cf", "cn_planes_0_3",
                                           "default_ignorable_code_point", "grapheme_extend", "lt"]}
    bits = {n: BitsetTable(src, n) for n in ["lowercase", "uppercase"]}
    ws = WhiteSpace(src)
    planes = lowercase_lut(src)
    heads = header_counts(src)

    # 1. Every decoded property equals test_data.rs for every char >= U+0080 (std's
    #    test_boolean_property), and its range count equals the header of unicode_data.rs.
    checks = [("case_ignorable", "CASE_IGNORABLE", "Case_Ignorable"), ("cf", "CF", "Cf"),
              ("cn_planes_0_3", "CN_PLANES_0_3", "Cn_Planes_0_3"),
              ("default_ignorable_code_point", "DEFAULT_IGNORABLE_CODE_POINT",
               "Default_Ignorable_Code_Point"),
              ("grapheme_extend", "GRAPHEME_EXTEND", "Grapheme_Extend"), ("lt", "LT", "Lt")]
    ranges = {}
    for mod, tname, hname in checks:
        rs = test_ranges(td, tname)
        ranges[mod] = rs
        cps = sum(b - a + 1 for a, b in rs)
        assert heads[hname] == (cps, len(rs)), (hname, heads[hname], cps, len(rs))
        tbl = skip[mod]
        pts = set(tbl.boundaries())
        for a, b in rs:
            pts.update((a, b + 1))
        bad = 0
        for p in sorted(pts):
            for c in (p - 1, p):
                if 0x80 <= c <= MAX and tbl.lookup(c) != in_ranges(rs, c):
                    bad += 1
        assert bad == 0, (mod, bad)
    for mod, tname, hname in [("lowercase", "LOWERCASE", "Lowercase"), ("uppercase", "UPPERCASE", "Uppercase")]:
        rs = test_ranges(td, tname)
        ranges[mod] = rs
        cps = sum(b - a + 1 for a, b in rs)
        assert heads[hname] == (cps, len(rs)), hname
        tbl = bits[mod]
        lim = tbl.limit()
        assert all(b < lim for a, b in rs)
        for c in range(0x80, lim):
            assert tbl.lookup(c) == in_ranges(rs, c), (mod, hex(c))
    rs_ws = test_ranges(td, "WHITE_SPACE")
    for c in range(0x80, 0x10000):
        assert ws.lookup(c) == in_ranges(rs_ws, c), hex(c)
    assert all(b < 0x10000 for a, b in rs_ws)
    ranges["white_space"] = rs_ws
    tl = test_to_lower(td)
    assert heads["to_lower"][0] == len(tl)
    for c in range(0x80, 0x20000):
        if 0xD800 <= c <= 0xDFFF:
            continue
        assert to_lower(planes, c) == tl.get(c, [c, 0, 0]), hex(c)
    for c in range(0x20000, MAX + 1, 0x101):
        assert to_lower(planes, c) == [c, 0, 0]
    assert all(k < 0x20000 for k in tl)
    # The only multi-char lowercase mapping, which ue_tables hard-codes.
    assert planes[0][1] == [(0x0130, [0x0069, 0x0307, 0x0000])] and planes[1][1] == [], planes[0][1]
    assert [k for k, v in tl.items() if v[1] != 0] == [0x130]
    # White_Space is the fixed list that ue_text::is_white_space spells out.
    assert rs_ws == [(0x85, 0x85), (0xA0, 0xA0), (0x1680, 0x1680), (0x2000, 0x200A), (0x2028, 0x2029),
                     (0x202F, 0x202F), (0x205F, 0x205F), (0x3000, 0x3000)], rs_ws

    # 2. The char predicates of core/src/char/methods.rs over the decoded tables.
    def is_control(c):                        # methods.rs 1120
        return c <= 0x1F or 0x7F <= c <= 0x9F

    def is_private_use(c):                    # methods.rs 1147
        return 0xE000 <= c <= 0xF8FF or 0xF0000 <= c <= 0xFFFFD or 0x100000 <= c <= 0x10FFFD

    def is_whitespace(c):                     # methods.rs 1087
        if c == 0x20 or 0x09 <= c <= 0x0D:
            return True
        if c <= 0x84:
            return False
        return ws.lookup(c)

    def is_grapheme_extender(c):              # methods.rs 1280
        return c > 0x2FF and skip["grapheme_extend"].lookup(c)

    def is_default_ignorable(c):              # methods.rs 1266
        return c > 0xAC and skip["default_ignorable_code_point"].lookup(c)

    def is_format_control(c):                 # methods.rs 1179
        return c > 0xAC and skip["cf"].lookup(c)

    def is_assigned(c):                       # methods.rs 1221
        if c <= 0x377:
            return True
        if 0x378 <= c <= 0x3FFFD:
            return not skip["cn_planes_0_3"].lookup(c)
        return (c == 0xE0001 or 0xE0020 <= c <= 0xE007F or 0xE0100 <= c <= 0xE01EF
                or 0xF0000 <= c <= 0xFFFFD or 0x100000 <= c <= 0x10FFFD)

    def escaped(c):                           # methods.rs 478-508, Debug for str's arguments
        return (is_control(c) or is_private_use(c) or is_whitespace(c) or is_grapheme_extender(c)
                or is_default_ignorable(c) or is_format_control(c) or not is_assigned(c))

    def is_case_ignorable(c):                 # methods.rs 1299
        if c < 0x80:
            return c in b"'.:^`"
        return skip["case_ignorable"].lookup(c)

    def is_cased(c):                          # methods.rs 828
        if 0x61 <= c <= 0x7A or 0x41 <= c <= 0x5A:
            return True
        if c <= 0xA9:
            return False
        return bits["lowercase"].lookup(c) or bits["uppercase"].lookup(c) or skip["lt"].lookup(c)

    def flags(c):
        return (1 if escaped(c) else 0) | (2 if is_case_ignorable(c) else 0) | (4 if is_cased(c) else 0)

    # Piecewise constant between these points.
    pts = {0, 0x80, 0xAA, 0xAD, 0x300, 0x378, 0x3FFFE, 0xE000, 0xF900, 0xE0001, 0xE0002, 0xE0020,
           0xE0080, 0xE0100, 0xE01F0, 0xF0000, 0xFFFFE, 0x100000, 0x10FFFE, 0x110000}
    for c in range(0, 0x100):
        pts.add(c)
    for rs in ranges.values():
        for a, b in rs:
            pts.update((a, b + 1))
    for c in range(0x10000, 0x10100):
        pts.add(c)
    pts = sorted(p for p in pts if p <= MAX)
    trans = []
    last = None
    for p in pts:
        f = flags(p)
        if f != last:
            trans.append((p, f))
            last = f
    # Spot-check the piecewise sweep against direct evaluation on every 7th code point.
    starts = [s for s, _ in trans]
    for c in range(0, MAX + 1, 7):
        i = bisect.bisect_right(starts, c) - 1
        assert trans[i][1] == flags(c), hex(c)
    assert len(trans) <= 65535

    lower = []
    for plane, (singles, _) in enumerate(planes):
        for (start, length, parity, delta) in singles:
            lower.append(((plane << 16) | start, length, 1 if parity else 0, delta & 0xFFFF))
    for i in range(1, len(lower)):
        assert lower[i - 1][0] + lower[i - 1][1] < lower[i][0]

    impl, spec = render(trans, lower)
    if args.check:
        ok = open(OUT_IMPL).read() == impl and open(OUT_SPEC).read() == spec
        print("ue_tables up to date" if ok else "ue_tables differs from the generator")
        sys.exit(0 if ok else 1)
    open(OUT_IMPL, "w").write(impl)
    open(OUT_SPEC, "w").write(spec)
    print("PROPS %d transitions, LOWER %d ranges; all checks against test_data.rs passed"
          % (len(trans), len(lower)))


HEADER = """// Generated by tools/gen_unicode.py from the Rust 1.99.1 standard library's Unicode tables
// (core/src/unicode/unicode_data.rs, UNICODE_VERSION 17.0.0), checked there against
// coretests/tests/unicode/test_data.rs. Do not edit; re-run the generator.
"""


def rows(vals, per=8):
    out = []
    for i in range(0, len(vals), per):
        out.append("    " + ", ".join(str(v) for v in vals[i:i + per]) + ",")
    return "\n".join(out)


def render(trans, lower):
    props = [(s << 3) | f for s, f in trans]
    lw = [(s << 9) | (n << 1) | p for s, n, p, _ in lower]
    ld = [d for _, _, _, d in lower]
    impl = HEADER + """
/// Runs of equal flags: a run begins at `entry >> 3`; bit 0 Debug escape, bit 1
/// Case_Ignorable, bit 2 Cased (see ue_tables.spec.mkt).
const PROPS: [u32; %d] = [
%s
];
const PROPS_LEN: usize = %d;

/// LOWERCASE_LUT singles of planes 0 and 1: `(start << 9) | (len << 1) | parity`.
const LOWER: [u32; %d] = [
%s
];
/// The matching i16 deltas as u16 two's complement.
const LOWER_DELTA: [u32; %d] = [
%s
];
const LOWER_LEN: usize = %d;

pub fn props(c: u32) -> u32 {
    if c > 1114111 {
        return 0;
    }
    let mut lo: usize = 0;
    let mut hi: usize = PROPS_LEN;
    while lo < hi
        invariant lo <= hi && hi <= PROPS_LEN
        decreases hi - lo
    {
        let mid: usize = lo + (hi - lo) / 2;
        if (PROPS[mid] >> 3) <= c {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 {
        return 0;
    }
    let f: u32 = PROPS[lo - 1] & 7;
    if f > 7 {
        return 0;
    }
    f
}

pub fn lower_char(c: u32) -> u32 {
    if c < 192 {
        if c >= 65 && c <= 90 {
            return c + 32;
        }
        return c;
    }
    if c >= 131072 {
        return c;
    }
    let mut lo: usize = 0;
    let mut hi: usize = LOWER_LEN;
    while lo < hi
        invariant lo <= hi && hi <= LOWER_LEN
        decreases hi - lo
    {
        let mid: usize = lo + (hi - lo) / 2;
        if (LOWER[mid] >> 9) <= c {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo > 0 {
        let e: u32 = LOWER[lo - 1];
        let start: u32 = e >> 9;
        let len: u32 = (e >> 1) & 255;
        let parity: u32 = e & 1;
        let d: u32 = LOWER_DELTA[lo - 1];
        if start <= c && c - start <= len && d <= 65535 {
            if parity == 0 || c %% 2 == start %% 2 {
                let plane: u32 = if c >= 65536 { 65536 } else { 0 };
                let low: u32 = c - plane;
                let sum: u32 = low + d;
                let out_low: u32 = if sum >= 65536 { sum - 65536 } else { sum };
                return plane + out_low;
            }
        }
    }
    // The only entry of LOWERCASE_LUT's multis: U+0130 -> U+0069 U+0307.
    if c == 304 {
        return LOWER_MULTI;
    }
    c
}
""" % (len(props), rows(props), len(props), len(lw), rows(lw), len(ld), rows(ld), len(lw))
    spec = HEADER + """
/// The value `lower_char` gives for U+0130, whose lowercase is the two chars U+0069 U+0307.
pub const LOWER_MULTI: u32 = 1114112;

/// Flags of code point `c` (0 above U+10FFFF): bit 0 when `<str as Debug>::fmt` writes `c`
/// as `\\u{..}` (is_control, is_private_use, is_whitespace, Grapheme_Extend above U+02FF,
/// Default_Ignorable_Code_Point or Cf above U+00AC, or unassigned; meaningful only for a
/// char that is not `"`, `\\\\`, `\\n`, `\\t`, `\\r`, `\\0` nor in 0x20..=0x7E, U+FF9E, U+FF9F),
/// bit 1 `char::is_case_ignorable`, bit 2 `char::is_cased`.
pub fn props(c: u32) -> u32
    ensures result <= 7;

example props(65) == 4;
example props(39) == 2;
example props(768) == 3;
example props(10) == 1;
example props(1114112) == 0;
example props(65) != 8;

/// `char::to_lowercase` of a single code point as `core::unicode::conversions::to_lower`
/// does it, or `LOWER_MULTI` for U+0130; `c` itself when it has no lowercase mapping.
pub fn lower_char(c: u32) -> u32
    ensures c <= 1114111 ==> result <= 1114112
    ensures c < 192 ==> result < 192;

example lower_char(65) == 97;
example lower_char(931) == 963;
example lower_char(304) == 1114112;
example lower_char(66560) == 66600;
example lower_char(223) == 223;
example lower_char(8490) == 107;
example lower_char(65) != 192;
"""
    return impl, spec


if __name__ == "__main__":
    main()
