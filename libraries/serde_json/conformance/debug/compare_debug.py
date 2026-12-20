"""Differential tests of the Makoto json_debug module (serde_json lane).

Builds the `debug_vectors` driver natively and compares, line by line:

* `escapes(code)` for every value 0..=0x10FFFF (surrogates included: false)
  and a few above, against `escape_debug_ext` evaluated with the predicates
  of rust_debug_model.py (the Rust 1.99.1 tables and lookups, not the
  generated range table).
* `debug_str_len` and `debug_str` on a corpus, against `rust_str_debug`
  below: a transcription of the `impl Debug for str` loop of fmt/mod.rs
  (byte-level printable fast path, `printable_range`, `esc.len() != 1`) over
  the same predicates, with the `\\u{..}` text written as Python's
  `'\\\\u{%x}' % c` (checked against the escape.rs transcription for every
  scalar). UTF-8 validity comes from Python's strict decoder.
* Rust-written expectations taken verbatim from rust-src tests (fmt.rs,
  char.rs, str.rs, str_lossy.rs) and serde_json's tests, converted to
  `Debug for str` form where the test is about a sibling function; these do
  not go through the Python model at all.

Run: python3.12 -I conformance/debug/compare_debug.py --kamotsu $K
"""
import argparse
import os
import random
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
import rust_debug_model as rdm  # noqa: E402

MAX_CHAR = 0x10FFFF


# --- reference ------------------------------------------------------------------

def esc_len(kind, c):
    """`EscapeDebug::len()`: printable 1, backslash 2, unicode `10 - start`."""
    if kind == "printable":
        return 1
    if kind == "backslash":
        return 2
    start = (32 - (c | 1).bit_length()) // 4 - 2
    return 10 - start


def utf8_width(lead):
    return 1 if lead < 0x80 else 2 if lead < 0xE0 else 3 if lead < 0xF0 else 4


class Reference:
    def __init__(self, model):
        self.model = model
        self.cache = {}

    def esc(self, c):
        v = self.cache.get(c)
        if v is None:
            v = self.model.escape_debug_ext(c)
            self.cache[c] = v
        return v

    def rust_str_debug(self, b):
        """fmt/mod.rs 2916-2962 on the UTF-8 bytes `b` of a valid str."""
        def needs_escape(x):
            return x > 0x7E or x < 0x20 or x == 0x5C or x == 0x22
        out = bytearray(b'"')
        pr_start = pr_end = 0
        rest = 0
        n = len(b)
        while rest < n:
            pos = rest
            while pos < n and not needs_escape(b[pos]):
                pos += 1
            if pos == n:
                pr_end += n - rest
                break
            pr_end += pos - rest
            rest = pos
            w = utf8_width(b[rest])
            c = ord(b[rest:rest + w].decode("utf-8"))
            kind, v = self.esc(c)
            if esc_len(kind, c) != 1:
                out += b[pr_start:pr_end]
                if kind == "backslash":
                    out += ("\\" + v).encode()
                else:
                    out += ("\\u{%x}" % c).encode()
                pr_start = pr_end + w
            pr_end += w
            rest += w
        out += b[pr_start:pr_end]
        out += b'"'
        return bytes(out)

    def expected_debug(self, text, frm, to):
        """The bytes debug_str writes, or None when it refuses the input."""
        if frm > to or to > len(text):
            return None
        piece = bytes(text[frm:to])
        try:
            piece.decode("utf-8")
        except UnicodeDecodeError:
            return None
        return self.rust_str_debug(piece)


def line_for(expected, capacity, at):
    if expected is None:
        return "0 0 none"
    n = len(expected)
    if at > capacity or capacity - at < n:
        return f"{n} 0 none"
    return f"{n} {at + n} {expected.hex()}"


# --- records --------------------------------------------------------------------

def rec_e(code):
    return b"e" + code.to_bytes(4, "big")


def rec_d(text, frm, to, capacity, at):
    assert len(text) <= 4096 and capacity <= 32768 and max(frm, to, at) <= 0xFFFF
    return (b"d" + capacity.to_bytes(2, "big") + at.to_bytes(2, "big") + frm.to_bytes(2, "big")
            + to.to_bytes(2, "big") + len(text).to_bytes(2, "big") + bytes(text))


def run_native(binary, records, chunk=100000):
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


# --- corpus ---------------------------------------------------------------------

def enc(c):
    return chr(c).encode("utf-8")


ESCAPE_KINDS = [0x22, 0x5C, 0x0A, 0x09, 0x0D, 0x00, 0x01, 0x0F, 0x10, 0x1F, 0x7F, 0x27, 0x20, 0x7E,
                0x80, 0x85, 0x9F, 0xA0, 0xA1, 0xAD, 0xE9, 0x2FF, 0x300, 0x36F, 0x370, 0x378,
                0x483, 0x600, 0x61C, 0x115F, 0x1680, 0x180E, 0x2000, 0x200A, 0x200B, 0x200D,
                0x2028, 0x2029, 0x202F, 0x205F, 0x2060, 0x3000, 0x3164, 0xD7FB, 0xD7FC, 0xD7FF,
                0xE000, 0xF8FF, 0xF900, 0xFE00, 0xFEFF, 0xFF9D, 0xFF9E, 0xFF9F, 0xFFA0, 0xFFF9,
                0xFFFD, 0xFFFE, 0xFFFF, 0x10000, 0x110BD, 0x1D173, 0x1F600, 0x1D4B6, 0x20000,
                0x3134A, 0x3347A, 0xE0000, 0xE0001, 0xE0020, 0xE007F, 0xE0100, 0xE01EF, 0xE01F0,
                0xEFFFF, 0xF0000, 0xFFFFD, 0xFFFFE, 0x100000, 0x10FFFD, 0x10FFFE, 0x10FFFF,
                0x7FF, 0x800, 0x6587]

MALFORMED = [
    b"\x80", b"\xbf", b"\xc0\x80", b"\xc1\xbf", b"\xc2", b"\xc2\x00", b"\xc2\xc0", b"\xdf",
    b"\xe0\x80\x80", b"\xe0\x9f\xbf", b"\xe0\xa0", b"\xe1\x80", b"\xed\xa0\x80", b"\xed\xbf\xbf",
    b"\xee\x80\x7f", b"\xef\xbf", b"\xf0\x80\x80\x80", b"\xf0\x8f\xbf\xbf", b"\xf0\x90\x80",
    b"\xf4\x90\x80\x80", b"\xf4\x8f\xbf\x7f", b"\xf5\x80\x80\x80", b"\xf8\x88\x80\x80\x80",
    b"\xfe", b"\xff", b"\xf0\x90", b"\xf0", b"\xe2\x82", b"\xc3\x28", b"\xa0\xa1",
    b"\xe2\x28\xa1", b"\xe2\x82\x28", b"\xf0\x28\x8c\xbc", b"\xf0\x90\x28\xbc", b"\xf0\x28\x8c\x28",
]


def boundary_points(ranges):
    pts = set()
    for a, b in ranges:
        for c in (a - 1, a, a + 1, b - 1, b, b + 1):
            if rdm.is_scalar(c):
                pts.add(c)
    for c in (0x7F, 0x80, 0x7FF, 0x800, 0xFFFF, 0x10000, 0xD7FF, 0xE000, MAX_CHAR):
        pts.add(c)
    return sorted(pts)


def random_text(rng, pools, max_chars):
    n = rng.randint(0, max_chars)
    out = bytearray()
    for _ in range(n):
        k = rng.random()
        if k < 0.35:
            c = rng.randint(0x20, 0x7E)
        elif k < 0.45:
            c = rng.choice([0x22, 0x5C, 0x0A, 0x09, 0x0D, 0x00, rng.randint(0, 0x1F), 0x7F])
        elif k < 0.60:
            c = rng.randint(0x80, 0x7FF)
        elif k < 0.75:
            c = rng.randint(0x800, 0xFFFF)
            if 0xD800 <= c <= 0xDFFF:
                c = 0xFFFD
        elif k < 0.85:
            c = rng.randint(0x10000, MAX_CHAR)
        else:
            c = rng.choice(pools)
        out += enc(c)
    return bytes(out)


def build_corpus(ref, ranges, n_random, seed):
    """[(group, text, from, to, capacity, at)]; capacity None = exact fit + slack."""
    rng = random.Random(seed)
    items = []

    def add(group, text, frm=None, to=None, capacity=None, at=0):
        frm = 0 if frm is None else frm
        to = len(text) if to is None else to
        items.append((group, bytes(text), frm, to, capacity, at))

    # every ASCII byte alone and in context
    for b in range(128):
        add("ascii", bytes([b]))
        add("ascii", bytes([b]), at=1)
        add("ascii", b"a" + bytes([b]) + b"z")
        add("ascii", bytes([b, b]) + "\u00e9".encode() + bytes([b]))
        add("ascii", b"\\" + bytes([b]) + b'"')
    # every escape kind, alone, doubled and in context
    for c in ESCAPE_KINDS:
        e = enc(c)
        add("kinds", e)
        add("kinds", e + e)
        add("kinds", b"ab" + e + b"cd", at=3)
        add("kinds", e + b'"' + e + b"\\")
    add("kinds", b"")
    # every code point at a boundary of the generated table, alone and in context
    pts = boundary_points(ranges)
    for c in pts:
        e = enc(c)
        add("bounds", e)
        add("bounds", b"x" + e + b"y")
    for i in range(0, len(pts) - 1, 2):
        add("bounds", enc(pts[i]) + enc(pts[i + 1]))
    # malformed UTF-8 alone, inside valid text, and after a valid prefix
    for m in MALFORMED:
        add("malformed", m)
        add("malformed", b"ok " + m + b" ok")
        add("malformed", "\u00e9\u6587".encode() + m)
    for b in range(0x80, 0x100):
        add("malformed", bytes([b]))
        add("malformed", b"a" + bytes([b]))
    for c in (0xD800, 0xDBFF, 0xDC00, 0xDFFF):  # surrogates encoded as 3 bytes
        add("malformed", bytes([0xE0 | (c >> 12), 0x80 | ((c >> 6) & 63), 0x80 | (c & 63)]))
    # sub-ranges: splits inside a character, empty, reversed and out-of-text spans
    sample = "a\u00e9\u6587\U0001F600\"\n".encode()
    for frm in range(0, len(sample) + 2):
        for to in range(0, len(sample) + 2):
            add("spans", sample, frm, to)
    # random byte strings (mostly malformed; Python's strict decoder decides)
    for _ in range(n_random // 4):
        t = bytes(rng.getrandbits(8) for _ in range(rng.randint(1, 12)))
        add("random-bytes", t)
    # random valid strings
    pools = pts + ESCAPE_KINDS
    for _ in range(n_random):
        add("random", random_text(rng, pools, 40))
    for _ in range(max(1, n_random // 50)):
        add("random-long", random_text(rng, pools, 900)[:4096])
    # longest expansion: 4096 ASCII controls
    add("long", bytes([1]) * 4096)
    add("long", bytes([0x1F]) * 4096)
    add("long", "\U0010FFFF".encode() * 1024)
    # fit tests: every capacity around the needed size, several offsets
    fit_pool = [it[1] for it in items if it[0] in ("kinds", "random")]
    for text in rng.sample(fit_pool, min(800, len(fit_pool))):
        exp = ref.expected_debug(text, 0, len(text))
        n = len(exp) if exp is not None else 4
        for capacity in range(0, n + 3):
            for at in sorted({0, 1, 2, capacity, capacity + 1}):
                add("fit", text, capacity=capacity, at=at)
    return items


# Rust-written Debug strings, used verbatim (see the module docstring).
def rust_written(rust_lib):
    cases = []
    # alloctests/tests/fmt.rs 71-74: format!("{:?}", &str)
    for s, want in rdm.RUST_TEST_CASES_STR_DEBUG:
        cases.append(("fmt.rs", s, want))
    # coretests/tests/char.rs test_escape_debug: char::escape_debug escapes the
    # single quote, str Debug does not; every other char gives the same text.
    for s, want in rdm.RUST_TEST_CASES_CHAR:
        if s == "'":
            want = "'"
        cases.append(("char.rs", s, '"' + want + '"'))
    # alloctests/tests/str.rs test_escape_debug: str::escape_debug escapes the
    # single quote and skips grapheme extenders after the first char; the
    # cases free of both read the same under Debug for str.
    for s, want in rdm.RUST_TEST_CASES_STR_ESCAPE_DEBUG:
        if "'" in s or "\u0301" in s[1:]:
            continue
        cases.append(("str.rs", s, '"' + want + '"'))
    # coretests/tests/str_lossy.rs debug(): the valid chunks use the same
    # escape_debug_ext arguments as Debug for str (lossy.rs 125-129).
    cases.append(("str_lossy.rs", " Goodbye\U0010d4ea", '" Goodbye\\u{10d4ea}"'))
    cases.append(("str_lossy.rs", "'", '"\'"'))
    # serde_json 1.0.151 tests/test.rs 1228: invalid type: string "hello"
    cases.append(("serde_json test.rs", "hello", '"hello"'))
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--random", type=int, default=5000, help="random valid strings")
    parser.add_argument("--seed", type=int, default=2916)
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--skip-escapes", action="store_true", help="skip the per-code-point run")
    args = parser.parse_args()
    kamotsu = args.kamotsu.resolve(strict=True)
    env = dict(os.environ, XDG_CACHE_HOME=str(HERE / "target" / "xdg-cache"))
    if not args.skip_build:
        t = time.time()
        subprocess.run([kamotsu, "--package", HERE, "build"], check=True, env=env)
        print(f"build: {time.time() - t:.0f} s", flush=True)
    binary = HERE / "target" / "debug" / "debug_vectors"

    t = time.time()
    model = rdm.Model()
    ref = Reference(model)
    ranges = rdm.escape_ranges(model)
    print(f"model: {len(ranges)} ranges ({time.time() - t:.0f} s)", flush=True)

    # the hex text against the escape.rs transcription, every scalar
    bad = sum(1 for c in range(MAX_CHAR + 1)
              if rdm.is_scalar(c) and rdm.escape_unicode_text(c) != "\\u{%x}" % c)
    print(f"escape_unicode transcription vs '\\\\u{{%x}}': {bad} differences", flush=True)
    if bad:
        raise SystemExit(1)

    failures = 0
    if not args.skip_escapes:
        t = time.time()
        codes = list(range(MAX_CHAR + 1)) + [0x110000, 0x110001, 0x1FFFFF, 0x7FFFFFFF, 0x80000000,
                                             0xFFFFFFFF, 0x10FFFF + 0x10000]
        records = [rec_e(c) for c in codes]
        expected = [("1" if rdm.is_scalar(c) and model.unicode_escapes(c) else "0") for c in codes]
        print(f"escapes corpus: {len(records)} codes, {expected.count('1')} escape "
              f"({time.time() - t:.0f} s)", flush=True)
        t = time.time()
        got = run_native(binary, records)
        diffs = [(c, w, g) for c, w, g in zip(codes, expected, got, strict=True) if w != g]
        print(f"escapes native: {len(records)} records, {len(diffs)} differences "
              f"({time.time() - t:.0f} s)", flush=True)
        for c, w, g in diffs[:20]:
            print(f"  escapes(0x{c:x}): expected {w}, got {g}", file=sys.stderr)
        failures += len(diffs)

    t = time.time()
    items = build_corpus(ref, ranges, args.random, args.seed)
    records, expected, labels, groups = [], [], [], {}
    for group, text, frm, to, capacity, at in items:
        exp = ref.expected_debug(text, frm, to)
        if capacity is None:
            capacity = min(32768, (len(exp) if exp is not None else 2) + at + 3)
        records.append(rec_d(text, frm, to, capacity, at))
        expected.append(line_for(exp, capacity, at))
        labels.append(f"{group}: text={text[:60]!r} from={frm} to={to} capacity={capacity} at={at}")
        g = groups.setdefault(group, [0, 0])
        g[0] += 1
        g[1] += exp is None
    for source, s, want in rust_written(rdm.RUST_LIB):
        text = s.encode("utf-8")
        w = want.encode("utf-8")
        mine = ref.expected_debug(text, 0, len(text))
        if mine != w:
            print(f"  python reference disagrees with {source} for {s!r}: {mine!r} vs {w!r}",
                  file=sys.stderr)
            failures += 1
        capacity = len(w) + 2
        records.append(rec_d(text, 0, len(text), capacity, 1))
        expected.append(line_for(w, capacity, 1))
        labels.append(f"rust-written ({source}): {s!r}")
        g = groups.setdefault("rust-written", [0, 0])
        g[0] += 1
    print("debug corpus: " + ", ".join(f"{k} {v[0]} ({v[1]} refused)" for k, v in groups.items())
          + f"; {len(records)} records ({time.time() - t:.0f} s)", flush=True)

    t = time.time()
    got = run_native(binary, records)
    errors = [(l, w, g) for l, w, g in zip(labels, expected, got, strict=True) if w != g]
    fits = sum(1 for w in expected if w.endswith(" 0 none") and not w.startswith("0 "))
    print(f"debug native: {len(records)} records, {len(errors)} differences "
          f"({fits} refused for room, {sum(1 for w in expected if w == '0 0 none')} refused input; "
          f"{time.time() - t:.0f} s)", flush=True)
    for l, w, g in errors[:30]:
        print(f"  {l}: expected {w[:120]!r}, got {g[:120]!r}", file=sys.stderr)
    failures += len(errors)
    if failures:
        raise SystemExit(1)
    print("all agree")


if __name__ == "__main__":
    main()
