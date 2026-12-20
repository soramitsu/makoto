#!/opt/homebrew/bin/python3.12
"""Differential run of ue_text (lower, lower_fixed, debug_str, trim) against an independent
Python transcription of Rust 1.99.1's rules.

    $K --package conformance build
    /opt/homebrew/bin/python3.12 -I -B conformance/compare_text.py [--quick] [--seed N]

The reference reads its Unicode data from coretests/tests/unicode/test_data.rs of the pinned
toolchain's rust-src: explicit ranges, which std's own tests assert equal to the lookups std
runs. The library's tables come from the other file, core/src/unicode/unicode_data.rs
(tools/gen_unicode.py), so a fault in decoding the compressed tables shows up here.
Source lines of each rule are quoted next to its transcription and in NOTES.md.

Python's own `str.lower()` (Unicode 15.0 in Python 3.12) is run as a second opinion and its
differences are counted and explained; `str.isprintable()` is NOT Rust's escape rule and is
not used.
"""

import argparse
import bisect
import os
import random
import re
import subprocess
import sys
import unicodedata

HERE = os.path.dirname(os.path.abspath(__file__))
BINARY = os.path.join(HERE, "target", "debug", "serde_urlencoded_vectors")
RUST_SRC = os.path.expanduser(
    "~/.rustup/toolchains/1.99.1-aarch64-apple-darwin/lib/rustlib/src/rust/library")
TEST_DATA = os.path.join(RUST_SRC, "coretests/tests/unicode/test_data.rs")
MAX_TEXT = 16777216
FULL = 0xFFFFFF

# ---------------------------------------------------------------------------------------
# Data: test_data.rs
# ---------------------------------------------------------------------------------------

_td = open(TEST_DATA, encoding="utf-8").read()


def _ranges(name):
    m = re.search(r"static %s: &\[RangeInclusive<char>; (\d+)\] = &\[(.*?)\n\];" % name, _td, re.S)
    rs = [(int(a, 16), int(b, 16)) for a, b in
          re.findall(r"'\\u\{([0-9a-f]+)\}'\.\.='\\u\{([0-9a-f]+)\}'", m.group(2))]
    assert len(rs) == int(m.group(1)), name
    return rs


def _to_lower():
    m = re.search(r"static TO_LOWER: &\[\(char, \[char; 3\]\); (\d+)\] = &\[(.*?)\n\];", _td, re.S)
    lit = r"'(?:\\u\{([0-9a-f]+)\}|([ -~]))'"

    def val(g):
        return int(g[0], 16) if g[0] else ord(g[1])
    out = {}
    for t in re.findall(r"\(%s, \[%s, %s, %s\]\)" % (lit, lit, lit, lit), m.group(2)):
        out[val(t[0:2])] = [val(t[2:4]), val(t[4:6]), val(t[6:8])]
    assert len(out) == int(m.group(1))
    return out


class RangeSet:
    def __init__(self, rs):
        self.starts = [a for a, _ in rs]
        self.rs = rs

    def __contains__(self, c):
        i = bisect.bisect_right(self.starts, c) - 1
        return i >= 0 and self.rs[i][0] <= c <= self.rs[i][1]


CASE_IGNORABLE = RangeSet(_ranges("CASE_IGNORABLE"))
CF = RangeSet(_ranges("CF"))
CN_PLANES_0_3 = RangeSet(_ranges("CN_PLANES_0_3"))
DICP = RangeSet(_ranges("DEFAULT_IGNORABLE_CODE_POINT"))
GRAPHEME_EXTEND = RangeSet(_ranges("GRAPHEME_EXTEND"))
LOWERCASE = RangeSet(_ranges("LOWERCASE"))
LT = RangeSet(_ranges("LT"))
UPPERCASE = RangeSet(_ranges("UPPERCASE"))
WHITE_SPACE = RangeSet(_ranges("WHITE_SPACE"))
TO_LOWER = _to_lower()

# ---------------------------------------------------------------------------------------
# core/src/char/methods.rs predicates (the test_data sets hold chars >= U+0080 only, as
# std's test_boolean_property checks them from '\u{80}'; the ASCII parts are spelled out by
# methods.rs itself)
# ---------------------------------------------------------------------------------------


def is_whitespace(c):        # methods.rs 1087: ' ' | '\x09'..='\x0d' => true, ..='\u{84}' => false
    if c == 0x20 or 0x09 <= c <= 0x0D:
        return True
    if c <= 0x84:
        return False
    return c in WHITE_SPACE


def is_control(c):           # methods.rs 1120
    return c <= 0x1F or 0x7F <= c <= 0x9F


def is_private_use(c):       # methods.rs 1147
    return 0xE000 <= c <= 0xF8FF or 0xF0000 <= c <= 0xFFFFD or 0x100000 <= c <= 0x10FFFD


def is_grapheme_extender(c):  # methods.rs 1280: self > '\u{02FF}' && Grapheme_Extend
    return c > 0x2FF and c in GRAPHEME_EXTEND


def is_default_ignorable(c):  # methods.rs 1266: self > '\u{AC}' && DICP
    return c > 0xAC and c in DICP


def is_format_control(c):    # methods.rs 1179: self > '\u{AC}' && Cf
    return c > 0xAC and c in CF


def is_assigned(c):          # methods.rs 1221
    if c <= 0x377:
        return True
    if c <= 0x3FFFD:
        return c not in CN_PLANES_0_3
    return (c == 0xE0001 or 0xE0020 <= c <= 0xE007F or 0xE0100 <= c <= 0xE01EF
            or 0xF0000 <= c <= 0xFFFFD or 0x100000 <= c <= 0x10FFFD)


def is_case_ignorable(c):    # methods.rs 1299
    if c < 0x80:
        return chr(c) in "'.:^`"
    return c in CASE_IGNORABLE


def is_cased(c):             # methods.rs 828
    if 0x61 <= c <= 0x7A or 0x41 <= c <= 0x5A:
        return True
    if c <= 0xA9:
        return False
    return c in LOWERCASE or c in UPPERCASE or c in LT


def to_lower_char(c):        # unicode_data.rs 1039: c < 0xC0 ASCII, else the LUT
    if c < 0xC0:
        return [c + 32 if 0x41 <= c <= 0x5A else c, 0, 0]
    return TO_LOWER.get(c, [c, 0, 0])


# ---------------------------------------------------------------------------------------
# alloc/src/str.rs to_lowercase (433-465) and map_uppercase_sigma (213-226)
# ---------------------------------------------------------------------------------------


def case_ignorable_then_cased(chars):
    for c in chars:
        if is_case_ignorable(c):
            continue
        return is_cased(c)
    return False


def rust_to_lowercase(text):
    cps = [ord(ch) for ch in text]
    out = []
    for i, c in enumerate(cps):
        if c == 0x3A3:
            final = case_ignorable_then_cased(reversed(cps[:i])) and not case_ignorable_then_cased(cps[i + 1:])
            out.append(0x3C2 if final else 0x3C3)
        else:
            a, b, d = to_lower_char(c)
            if b == 0:
                out.append(a)
            elif d == 0:
                out += [a, b]
            else:
                out += [a, b, d]
    return "".join(chr(c) for c in out)


# ---------------------------------------------------------------------------------------
# core/src/fmt/mod.rs <str as Debug>::fmt (2916-2962) with escape_debug_ext (methods.rs
# 478-508), EscapeDebugExtArgs { escape_grapheme_extender: true, escape_single_quote: false,
# escape_double_quote: true } for every char; escape.rs: `\u{` lowercase hex, no leading
# zeros, `}`
# ---------------------------------------------------------------------------------------

BACKSLASH = {0x22: '\\"', 0x5C: "\\\\", 0x0A: "\\n", 0x09: "\\t", 0x0D: "\\r", 0x00: "\\0"}


def escape_char(c, single_quote=False, grapheme_ext=True):
    if c in BACKSLASH:
        return BACKSLASH[c]
    if c == 0x27 and single_quote:
        return "\\'"
    if 0x20 <= c <= 0x7E or c in (0xFF9E, 0xFF9F):
        return chr(c)
    if (is_control(c) or is_private_use(c) or is_whitespace(c)
            or (grapheme_ext and is_grapheme_extender(c)) or is_default_ignorable(c)
            or is_format_control(c) or not is_assigned(c)):
        return "\\u{%x}" % c
    return chr(c)


def rust_debug_str(text):
    return '"' + "".join(escape_char(ord(ch)) for ch in text) + '"'


def rust_str_escape_debug(text):
    """`str::escape_debug` (core/src/str/mod.rs): grapheme extenders escaped only as the
    first char, `'` escaped. Used only to replay std's test_escape_debug expectations."""
    out = []
    for i, ch in enumerate(text):
        out.append(escape_char(ord(ch), single_quote=True, grapheme_ext=(i == 0)))
    return "".join(out)


# core/src/str/mod.rs 2187: trim_matches(char::is_whitespace)
def rust_trim(text):
    i, j = 0, len(text)
    while i < j and is_whitespace(ord(text[i])):
        i += 1
    while j > i and is_whitespace(ord(text[j - 1])):
        j -= 1
    return len(text[:i].encode()), len(text[:j].encode())


# ---------------------------------------------------------------------------------------
# Reference lines
# ---------------------------------------------------------------------------------------


def decode(b):
    try:
        return b.decode("utf-8")      # strict: Rust's `str::from_utf8` accepts the same set
    except UnicodeDecodeError:
        return None


def ref_line(rec):
    op, olen, b = rec
    t = decode(b) if len(b) <= MAX_TEXT else None
    if op == 1:
        if t is None:
            return "T1 NO"
        r = rust_to_lowercase(t).encode()
        if olen != FULL and len(r) > olen:
            return "T1 NO"
        return "T1 OK " + (r.hex() or "-")
    if op == 2:
        if t is None:
            return "T2 2"
        return "T2 %d" % (0 if rust_to_lowercase(t) == t else 1)
    if op == 3:
        if t is None:
            return "T3 NO"
        r = rust_debug_str(t).encode()
        if olen != FULL and len(r) > olen:
            return "T3 NO"
        return "T3 OK " + r.hex()
    if op == 4:
        if t is None:
            return "T4 NO"
        return "T4 %d %d" % rust_trim(t)
    raise ValueError(op)


def wire(rec):
    op, olen, b = rec
    return bytes([op]) + olen.to_bytes(3, "big") + b


# ---------------------------------------------------------------------------------------
# Known answers from the Rust 1.99.1 test suite (library/alloctests/tests/str.rs, fmt.rs,
# library/coretests/tests/char.rs), checked against the reference first
# ---------------------------------------------------------------------------------------

LOWER_KNOWN = [   # alloctests/tests/str.rs fn to_lowercase (1864-1913)
    ("", ""), ("AÉǅaé ", "aéǆaé "), ("ΑΣ", "ας"), ("Α'Σ", "α'ς"), ("Α''Σ", "α''ς"),
    ("ΑΣ Α", "ας α"), ("Α'Σ Α", "α'ς α"), ("Α''Σ Α", "α''ς α"), ("ΑΣ' Α", "ας' α"),
    ("ΑΣ'' Α", "ας'' α"), ("Α'Σ' Α", "α'ς' α"), ("Α''Σ'' Α", "α''ς'' α"), ("Α Σ", "α σ"),
    ("Α 'Σ", "α 'σ"), ("Α ''Σ", "α ''σ"), ("Σ", "σ"), ("'Σ", "'σ"), ("''Σ", "''σ"),
    ("ΑΣΑ", "ασα"), ("ΑΣ'Α", "ασ'α"), ("ΑΣ''Α", "ασ''α"),
    ("abcdefghijklmnoΣ", "abcdefghijklmnoς"), ("abcdefghijklmnopΣ", "abcdefghijklmnopς"),
    ("abcdefghijklmnopqΣ", "abcdefghijklmnopqς"), ("İ" * 512, "i\u0307" * 512), ("A" * 511, "a" * 511),
]
CHAR_LOWER_KNOWN = [  # coretests/tests/char.rs test_to_lowercase (155-180)
    ("A", "a"), ("Ö", "ö"), ("ß", "ß"), ("Ü", "ü"), ("💩", "💩"), ("Σ", "σ"), ("Τ", "τ"), ("Ι", "ι"),
    ("Γ", "γ"), ("Μ", "μ"), ("Α", "α"), ("ǅ", "ǆ"), ("ﬁ", "ﬁ"), ("İ", "i\u0307"),
]
DEBUG_KNOWN = [   # alloctests/tests/fmt.rs 71-74: format!("{:?}", str)
    ("true", '"true"'), ("foo\nbar", '"foo\\nbar"'),
    ("foo\n\"bar\"\r\n'baz'\t\\qux\\", r'"foo\n\"bar\"\r\n' + "'baz'" + r'\t\\qux\\"'),
    ("foo\0bar\x01baz\x7fqux", r'"foo\0bar\u{1}baz\u{7f}qux"'),
]
CHAR_ESCAPE_KNOWN = [  # coretests/tests/char.rs test_escape_debug (275-304): char::escape_debug
    ("\n", "\\n"), ("\r", "\\r"), ("'", "\\'"), ('"', '\\"'), (" ", " "), ("a", "a"), ("~", "~"),
    ("é", "é"), ("文", "文"), ("\x00", "\\0"), ("\x1f", "\\u{1f}"), ("\x7f", "\\u{7f}"),
    ("\x80", "\\u{80}"), ("\xff", "\xff"), ("\u011b", "\u011b"), ("\U0001d4b6", "\U0001d4b6"),
    ("\u0301", "\\u{301}"), ("\u200b", "\\u{200b}"), ("\ue000", "\\u{e000}"),
    ("\U00100000", "\\u{100000}"), ("\uff9e", "\uff9e"), ("\uff9f", "\uff9f"),
]
STR_ESCAPE_KNOWN = [  # alloctests/tests/str.rs test_escape_debug (1140-1161): str::escape_debug
    ("abc", "abc"), ("a c", "a c"), ("éèê", "éèê"), ("\0\r\n\t", "\\0\\r\\n\\t"),
    ("'\"\\", "\\'\\\"\\\\"), ("\x7f\xff", "\\u{7f}\xff"), ("\u0100\uffff", "\u0100\\u{ffff}"),
    ("\U00010000\U0010ffff", "\U00010000\\u{10ffff}"), ("ab\u200b", "ab\\u{200b}"),
    ("\U0010d4ea\r", "\\u{10d4ea}\\r"), ("\u0301a\u0301bé\ue000", "\\u{301}a\u0301bé\\u{e000}"),
]
TRIM_KNOWN = [    # alloctests/tests/str.rs test_trim (860-867)
    ("", ""), ("a", "a"), ("    ", ""), ("    blah     ", "blah"), ("\nwut   \u3000  ", "wut"),
    (" hey dude ", "hey dude"),
]


def validate_reference():
    bad = 0
    for a, b in LOWER_KNOWN + CHAR_LOWER_KNOWN:
        if rust_to_lowercase(a) != b:
            print("reference lower disagrees:", repr(a))
            bad += 1
    for a, b in DEBUG_KNOWN:
        if rust_debug_str(a) != b:
            print("reference debug disagrees:", repr(a), rust_debug_str(a), b)
            bad += 1
    for a, b in CHAR_ESCAPE_KNOWN:
        if escape_char(ord(a), single_quote=True) != b:
            print("reference char escape disagrees:", repr(a))
            bad += 1
    for a, b in STR_ESCAPE_KNOWN:
        if rust_str_escape_debug(a) != b:
            print("reference str escape disagrees:", repr(a))
            bad += 1
    for a, b in TRIM_KNOWN:
        s, e = rust_trim(a)
        if a.encode()[s:e].decode() != b:
            print("reference trim disagrees:", repr(a))
            bad += 1
    return bad


def known_records():
    recs = []
    for a, _ in LOWER_KNOWN + CHAR_LOWER_KNOWN:
        recs.append((1, FULL, a.encode()))
        recs.append((2, FULL, a.encode()))
    for a, _ in DEBUG_KNOWN + CHAR_ESCAPE_KNOWN + STR_ESCAPE_KNOWN:
        recs.append((3, FULL, a.encode()))
    for a, _ in TRIM_KNOWN:
        recs.append((4, FULL, a.encode()))
    return recs


# ---------------------------------------------------------------------------------------
# Corpus
# ---------------------------------------------------------------------------------------

SIGMA_ALPHABET = ["Σ", "Α", "α", "'", ".", " ", "\u0301", "\u00ad", "a", "A", "1", "\u02b0", "\u0345",
                  "\u1d2c", "ς", "σ", ":", "^", "`", "\u2019", "\u0307", "İ", "\U0001d400", "\u2160",
                  "\u24b6", "ǅ", "\u00aa", "\u00b7", "\u1f88", "\u200d"]
WS_ALPHABET = [" ", "\t", "\n", "\x0b", "\x0c", "\r", "\x85", "\xa0", "\u1680", "\u2000", "\u2005",
               "\u200a", "\u2028", "\u2029", "\u202f", "\u205f", "\u3000", "\u200b", "\u180e",
               "\ufeff", "\x1c", "\x1f", "a", "é", "\u0301", "x y"]
BAD_UTF8 = [b"\x80", b"\xbf", b"\xc0\x80", b"\xc1\xbf", b"\xc2", b"\xe0\x80\x80", b"\xe0\x9f\xbf",
            b"\xed\xa0\x80", b"\xed\xbf\xbf", b"\xf0\x80\x80\x80", b"\xf0\x8f\xbf\xbf", b"\xf4\x90\x80\x80",
            b"\xf5\x80\x80\x80", b"\xff", b"\xfe", b"\xe2\x82", b"\xf0\x9f\x98", b"\xc3\x28"]


def scalar_values(step):
    for c in range(0, 0x110000, step):
        if not 0xD800 <= c <= 0xDFFF:
            yield c


def chunks(cps, size):
    for i in range(0, len(cps), size):
        yield "".join(chr(c) for c in cps[i:i + size]).encode()


def corpus(rng, quick):
    recs = known_records()
    every = [c for c in scalar_values(1)]
    # Every scalar value through debug_str and lower, 512 per record.
    for b in chunks(every, 512):
        recs.append((3, FULL, b))
        recs.append((1, FULL, b))
    # lower_fixed char by char: every TO_LOWER key and image, both sigmas, and a sample.
    singles = set(TO_LOWER) | {v[0] for v in TO_LOWER.values()} | {0x3A3, 0x3C2, 0x3C3, 0x130, 0x131}
    singles |= set(scalar_values(97 if quick else 13))
    for c in sorted(singles):
        if not 0xD800 <= c <= 0xDFFF:
            recs.append((2, FULL, chr(c).encode()))
    # Debug escapes char by char around every property boundary.
    for rs in (GRAPHEME_EXTEND, CF, DICP, CN_PLANES_0_3, WHITE_SPACE):
        for a, b in rs.rs:
            for c in (a - 1, a, b, b + 1):
                if 0 <= c <= 0x10FFFF and not 0xD800 <= c <= 0xDFFF:
                    recs.append((3, FULL, chr(c).encode()))
    # Sigma contexts.
    for _ in range(4000 if quick else 40000):
        t = "".join(rng.choice(SIGMA_ALPHABET) for _ in range(rng.randint(0, 9)))
        recs.append((1, FULL, t.encode()))
        recs.append((2, FULL, t.encode()))
    # Trim.
    for _ in range(3000 if quick else 30000):
        t = "".join(rng.choice(WS_ALPHABET) for _ in range(rng.randint(0, 8)))
        recs.append((4, FULL, t.encode()))
    for c in scalar_values(1 if not quick else 7):
        if is_whitespace(c) or c in (0x200B, 0x180E, 0xFEFF) or c % 4099 == 0:
            recs.append((4, FULL, (chr(c) + "x" + chr(c)).encode()))
    # Invalid UTF-8 anywhere, for every operation.
    for _ in range(2000 if quick else 20000):
        good = "".join(rng.choice(SIGMA_ALPHABET + WS_ALPHABET) for _ in range(rng.randint(0, 5))).encode()
        k = rng.randint(0, len(good))
        while k > 0 and k < len(good) and 0x80 <= good[k] <= 0xBF:
            k -= 1
        b = good[:k] + rng.choice(BAD_UTF8) + good[k:]
        if rng.random() < 0.3:
            b = bytes(rng.randrange(256) for _ in range(rng.randint(1, 8)))
        recs.append((rng.randint(1, 4), FULL, b))
    # Buffer limits: exactly the result, one byte short, none.
    for _ in range(1000 if quick else 10000):
        t = "".join(rng.choice(SIGMA_ALPHABET + WS_ALPHABET + ["\x00", '"', "\\", "\ue000", "\U0010ffff"])
                    for _ in range(rng.randint(0, 6)))
        op = rng.choice([1, 3])
        need = len((rust_to_lowercase(t) if op == 1 else rust_debug_str(t)).encode())
        for olen in (need, max(need - 1, 0), 0, 2 * len(t.encode()) if op == 1 else 6 * len(t.encode()) + 2):
            recs.append((op, olen, t.encode()))
    return recs


def second_opinion(rng):
    """Python's str.lower() (Unicode %s) on random text of chars assigned in that version.""" \
        % unicodedata.unidata_version
    differ = 0
    examples = []
    pool = [c for c in scalar_values(1) if unicodedata.category(chr(c)) not in ("Cn", "Cs")]
    pool_case = [c for c in pool if chr(c).lower() != chr(c) or c in (0x3A3,)]
    for i in range(20000):
        src = pool_case if i % 2 else pool
        t = "".join(chr(rng.choice(src)) for _ in range(rng.randint(1, 6)))
        if t.lower() != rust_to_lowercase(t):
            differ += 1
            if len(examples) < 5:
                examples.append(t)
    return differ, examples


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261219)
    ap.add_argument("--show", type=int, default=10)
    args = ap.parse_args()
    if not os.path.exists(BINARY):
        sys.exit("build the harness first: $K --package conformance build")
    ref_bad = validate_reference()
    print("reference vs Rust test-suite answers: %d disagreements" % ref_bad)
    rng = random.Random(args.seed)
    differ, examples = second_opinion(random.Random(args.seed + 1))
    print("Python %s str.lower() second opinion: %d of 20000 random texts differ%s"
          % (unicodedata.unidata_version, differ,
             (" (e.g. %s)" % ", ".join("U+" + "/".join("%04X" % ord(ch) for ch in t) for t in examples))
             if examples else ""))
    recs = corpus(rng, args.quick)
    mismatches = 0
    counts = {}
    batch = 5000
    for i in range(0, len(recs), batch):
        part = recs[i:i + batch]
        payload = b"".join(bytes([6]) + len(wire(r)).to_bytes(3, "big") + wire(r) for r in part)
        p = subprocess.run([BINARY], input=payload, capture_output=True)
        lines = p.stdout.decode("ascii", "replace").split("\n")
        if p.returncode != 0:
            print("harness exit code", p.returncode, p.stderr[:400])
            mismatches += 1
        for k, rec in enumerate(part):
            got = lines[k] if k < len(lines) else "<missing>"
            want = ref_line(rec)
            counts[rec[0]] = counts.get(rec[0], 0) + 1
            if got != want:
                mismatches += 1
                if mismatches <= args.show:
                    print("MISMATCH op %d out %d input %r\n  got  %s\n  want %s"
                          % (rec[0], rec[1], rec[2][:120], got[:200], want[:200]))
    total = sum(counts.values())
    print("records: %d (lower %d, lower_fixed %d, debug_str %d, trim %d), mismatches: %d"
          % (total, counts.get(1, 0), counts.get(2, 0), counts.get(3, 0), counts.get(4, 0), mismatches))
    sys.exit(1 if (mismatches or ref_bad) else 0)


if __name__ == "__main__":
    main()
