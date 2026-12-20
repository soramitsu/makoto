#!/usr/bin/env python3.12
"""Differential test of libraries/language_tags against a transliteration of the Rust
code it ports (no Rust build is run here):

  * actix-http 3.18.12 `from_comma_delimited` and `QualityItem::from_str`, actix-web 4.15
    `Preference::from_str`, `http::HeaderValue::to_str`;
  * `f32::from_str` (Rust grammar, written as a regular expression) with exact
    round-to-nearest-even `f32` arithmetic on `fractions.Fraction`, then
    `Quality::try_from` (`0.0..=1.0`, `(v * 1000f32) as u16`);
  * language-tags 0.3.2 `LanguageTag::parse` and `primary_language`;
  * `str::trim` with Rust's White_Space set, `str::eq_ignore_ascii_case`.

The library computes the quality from the decimal digits with integers and a table of
five f32 boundaries; the reference computes it with exact f32 arithmetic, so the two
are independent. Every q-value of up to four characters over `0-9 . e E + -`, and all
five-character ones in the full run, are compared.

Usage (from libraries/language_tags):
  $K --package conformance build
  python3.12 -I conformance/compare.py [--quick] [--seed N] [--show N]
"""

import argparse
import itertools
import os
import random
import re
import subprocess
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
BINARY = os.path.join(HERE, "target", "debug", "language_tags_vectors")

# ---------------------------------------------------------------------------------------
# f32 and Quality
# ---------------------------------------------------------------------------------------

F32_RE = re.compile(r"[+-]?(?:[0-9]+\.?[0-9]*|\.[0-9]+)(?:[eE][+-]?[0-9]+)?")
SPECIAL_RE = re.compile(r"[+-]?(?:inf|infinity|nan)", re.I)


def f32_round(x):
    if x == 0:
        return Fraction(0)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if Fraction(2) ** e > x:
        e -= 1
    e = max(e, -126)
    if e > 127:
        return None  # overflow to infinity
    ulp = Fraction(2) ** (e - 23)
    q, r = divmod(x / ulp, 1)
    q = int(q)
    if r > Fraction(1, 2) or (r == Fraction(1, 2) and q % 2 == 1):
        q += 1
    v = q * ulp
    if v >= Fraction(2) ** 128:
        return None
    return v


def parse_f32(s):
    """Returns (sign, magnitude Fraction) or None; specials -> 'special'."""
    if F32_RE.fullmatch(s):
        neg = s.startswith("-")
        body = s.lstrip("+-")
        mant, _, exp = body.replace("E", "e").partition("e")
        ip, _, fp = mant.partition(".")
        digits = (ip + fp) or "0"
        value = Fraction(int(digits)) * Fraction(10) ** (int(exp or "0") - len(fp))
        return neg, value
    if SPECIAL_RE.fullmatch(s):
        return "special"
    return None


def quality(qv):
    """Quality::try_from(qv.parse::<f32>()) in thousandths, or None."""
    p = parse_f32(qv)
    if p is None or p == "special":
        return None
    neg, mag = p
    a = f32_round(mag)
    if a is None:
        return None
    if neg and a != 0:
        return None
    if a > 1:
        return None
    b = f32_round(a * 1000)
    return int(b)


# ---------------------------------------------------------------------------------------
# language-tags 0.3.2
# ---------------------------------------------------------------------------------------

GRANDFATHERED = ["art-lojban", "cel-gaulish", "en-GB-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak",
                 "i-klingon", "i-lux", "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "no-bok",
                 "no-nyn", "sgn-BE-FR", "sgn-BE-NL", "sgn-CH-DE", "zh-guoyu", "zh-hakka", "zh-min",
                 "zh-min-nan", "zh-xiang"]


def is_alpha(s):
    return all(c.isascii() and c.isalpha() for c in s)


def is_num(s):
    return all(c in "0123456789" for c in s)


def is_alnum(s):
    return all(c.isascii() and c.isalnum() for c in s)


def parse_tag(inp):
    """LanguageTag::parse: None, or the byte length of primary_language()."""
    for g in GRANDFATHERED:
        if g.lower() == inp.lower() and len(g) == len(inp) and inp.isascii():
            return len(inp)
    if inp.startswith("x-") or inp.startswith("X-"):
        if not all((c.isascii() and c.isalnum()) or c == "-" for c in inp):
            return None
        if len(inp) == 2:
            return None
        return len(inp)
    state = "start"
    expected = False
    language_end = 0
    extlangs = 0
    pos = 0
    for sub in inp.split("-"):
        end = pos + len(sub.encode())
        pos = end + 1
        n = len(sub.encode())
        if n == 0 or n > 8:
            return None
        if state == "start":
            if n < 2 or not is_alpha(sub):
                return None
            language_end = end
            state = "lang" if n < 4 else "extlang"
        elif state == "private":
            if not is_alnum(sub):
                return None
            expected = False
        elif sub in ("x", "X"):
            if state == "ext" and expected:
                return None
            state, expected = "private", True
        elif n == 1 and is_alnum(sub):
            if state == "ext" and expected:
                return None
            state, expected = "ext", True
        elif state == "ext":
            if not is_alnum(sub):
                return None
            expected = False
        elif state == "lang" and n == 3 and is_alpha(sub):
            extlangs += 1
            if extlangs > 3:
                return None
        elif state in ("lang", "extlang") and n == 4 and is_alpha(sub):
            state = "script"
        elif state in ("lang", "extlang", "script") and ((n == 2 and is_alpha(sub)) or (n == 3 and is_num(sub))):
            state = "region"
        elif state in ("lang", "extlang", "script", "region") and is_alnum(sub) and (
                (n >= 5 and is_alpha(sub[0:1])) or (n >= 4 and is_num(sub[0:1]))):
            state = "region"
        else:
            return None
    if state in ("ext", "private") and expected:
        return None
    return language_end


# ---------------------------------------------------------------------------------------
# actix Accept-Language
# ---------------------------------------------------------------------------------------

ASCII_WS = " \t\n\x0b\x0c\r"


def trim_span(t, s, e, ws=ASCII_WS):
    while s < e and chr(t[s]) in ws:
        s += 1
    while e > s and chr(t[e - 1]) in ws:
        e -= 1
    return s, e


def first_invisible(v):
    for i, b in enumerate(v):
        if not (b == 9 or 32 <= b <= 126):
            return i
    return len(v)


def items(v):
    """AcceptLanguage::parse over one header value, as (any, start, end, primary_end, quality, next)."""
    out = []
    pieces = []
    p = 0
    while True:
        c = v.find(b",", p)
        if c < 0:
            pieces.append((p, len(v), len(v)))
            break
        pieces.append((p, c, c + 1))
        p = c + 1
    for (ps, pe, nxt) in pieces:
        s, e = trim_span(v, ps, pe)
        if s == e:
            continue
        r = quality_item(v, s, e)
        if r is not None:
            out.append(r + (nxt,))
    return out


def quality_item(v, s, e):
    raw = (s, e)
    q = 1000
    semi = v.rfind(b";", s, e)
    if semi >= 0:
        vs, ve = trim_span(v, s, semi)
        qs, qe = trim_span(v, semi + 1, e)
        if qe - qs < 2:
            return None
        if v[qs:qs + 2] in (b"q=", b"Q="):
            qv = v[qs + 2:qe]
            if len(qv) > 5:
                return None
            qq = quality(qv.decode("latin-1"))
            if qq is None:
                return None
            q = qq
            raw = (vs, ve)
    rs, re_ = trim_span(v, raw[0], raw[1])
    # A value actix refuses is still walked by the library; bytes >= 128 are never tag
    # characters, so reading them as Latin-1 keeps the same outcome.
    text = v[rs:re_].decode("latin-1")
    if text == "*":
        return (1, rs, re_, re_, q)
    pl = parse_tag(text)
    if pl is None:
        return None
    return (0, rs, re_, rs + pl, q)


# Rust char::is_whitespace (White_Space).
UNICODE_WS = "\t\n\x0b\x0c\r \x85\xa0\u1680" + "".join(chr(c) for c in range(0x2000, 0x200B)) + "\u2028\u2029\u202f\u205f\u3000"


def parse_trimmed(b):
    t = b.decode("utf-8")
    s = len(t) - len(t.lstrip(UNICODE_WS))
    stripped = t.strip(UNICODE_WS)
    bs = len(t[:s].encode())
    be = bs + len(stripped.encode())
    pl = parse_tag(stripped) if stripped else None
    if pl is None:
        return (0, 0, 0, 0)
    return (1, bs, be, bs + pl)


def ref_line(mode, d):
    if mode == 1:
        parts = ["V %d" % first_invisible(d)]
        for it in items(d):
            parts.append("%d,%d,%d,%d,%d,%d" % it)
        return " ".join(parts)
    if mode == 2:
        try:
            text = d.decode("ascii")
        except UnicodeDecodeError:
            return "T 0 0 0 0"
        pl = parse_tag(text) if text else None
        return "T 0 0 0 0" if pl is None else "T 1 0 %d %d" % (len(d), pl)
    if mode == 3:
        return "T %d %d %d %d" % parse_trimmed(d)
    if mode == 4:
        start, end, bl = d[0], d[1], d[2]
        b, a = d[3:3 + bl], d[3 + bl:]
        ok = start <= end <= len(a) and end - start == len(b) and a[start:end].lower() == b
        return "Q %d" % ok
    raise ValueError(mode)


# ---------------------------------------------------------------------------------------
# Corpus
# ---------------------------------------------------------------------------------------

BROWSER = [
    "en-US,en;q=0.9", "ja,en-US;q=0.9,en;q=0.8", "ja-JP,ja;q=0.9,en-US;q=0.8,en;q=0.7", "niu", "niu-NU,niu;q=0.9,en;q=0.8",
    "fr-CH, fr;q=0.9, en;q=0.8, de;q=0.7, *;q=0.5", "*", "*;q=0", "en;q=0", "en;q=0.001,ja;q=0.002", "de-DE,de;q=0.9",
    "zh-CN,zh;q=0.9,en;q=0.8", "en-GB,en-US;q=0.9,en;q=0.8", "es-419,es;q=0.9", "pt-BR,pt;q=0.9,en-US;q=0.8,en;q=0.7",
    "en-US,en;q=0.9,ja;q=0.8,niu;q=0.7", "EN", "Ja-jp", "NIU;Q=1", "en;q=1.0", "en;q=1.000", "en;q=1.001", "en;q=0.251",
    "en;q=0.253", "en;q=0.502", "en;q=0.506", "en;q=0.511", "i-klingon;q=0.5", "x-pirate", "sgn-BE-FR", "en-GB-oed",
    "", " ", ",", ",,", " , en , ", "en;", "en;q", "en;q=", "en; q=0.5", "en ;q=0.5", "en;q=0.5;q=0.4", "en;level=1;q=0.5",
    "en;q =0.5", "en;q= 0.5", "en;q=0.5 ", ";q=0.5", "*;q=0.5", " * ", "en-", "-en", "en--US", "e", "toolongsub",
    "en;q=.5", "en;q=5e-1", "en;q=1e0", "en;q=1E-0", "en;q=+0.5", "en;q=-0", "en;q=-0.0", "en;q=-0.1", "en;q=inf",
    "en;q=nan", "en;q=NaN", "en;q=1e999", "en;q=0e999", "en;q=1e-99", "en;q=0x1", "en\t;\tq=0.5", "en;Q=0.5",
    "en-US;q=0.8,en;q=0.8", "a,b,c", "zh-min-nan;q=0.3", "zh-Hant-TW", "sr-Latn-RS;q=0.4", "de-CH-1901",
]

TAGS = [
    "de", "zh-Hant", "zh-cmn-Hans-CN", "zh-yue-HK", "sr-Latn-RS", "sl-rozaj-biske", "de-CH-1901", "hy-Latn-IT-arevela",
    "en-US-u-islamcal", "en-a-myext-b-another", "x-whatever", "qaa-Qaaa-QM-x-southern", "de-Qaaa", "sl-nedis",
    "de-419-DE", "a-DE", "ar-a-aaa-b-bbb-a-ccc", "en--US", "-en", "en-", "toolongsubtag", "en-x", "en-a", "en-a-x-y",
    "abcd-efg", "en-abc-def-ghi-jkl", "en-abc-def-ghi", "abcde", "abcdefgh", "abcdefghi", "en-1234", "en-12345",
    "en-a1234", "en-abcde", "en-US-x-twain", "en-x-a-b-c", "x-", "X-", "x", "X-ABC", "x-a-", "x-a--b", "i-ami",
    "I-AMI", "Art-Lojban", "art-lojban-x", "i-default", "i", "en-GB-OED", "zh-min-nan", "zh-min-nan-x", "en-us",
    "EN-us", "en-Latn", "en-Latn-US-valencia", "en-0a", "en-a0", "fr-FR-1606nict", "en-u", "en-u-x", "en-u-a-b",
    "aaa-bbb-ccc-ddd-eee", "en_US", "en US", "en.US", "*", "123", "e1", "ja-JP-u-ca-japanese",
]


def random_subtag(rng):
    n = rng.choice([0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 6, 8, 9])
    kind = rng.random()
    if kind < 0.5:
        alphabet = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
    elif kind < 0.7:
        alphabet = "0123456789"
    elif kind < 0.95:
        alphabet = "abcxyzXA0129"
    else:
        alphabet = "ab_ .;*"
    s = "".join(rng.choice(alphabet) for _ in range(n))
    if rng.random() < 0.05:
        s = rng.choice(["x", "X", "a", "u", "1"])
    return s


def random_tag(rng):
    return "-".join(random_subtag(rng) for _ in range(rng.choice([1, 1, 2, 2, 3, 3, 4, 5, 6])))


Q_ALPHABET = "0123456789.eE+-"


def random_q(rng):
    return "".join(rng.choice(Q_ALPHABET) for _ in range(rng.randrange(0, 7)))


def random_item(rng):
    r = rng.random()
    if r < 0.1:
        base = "*"
    elif r < 0.2:
        base = rng.choice(TAGS)
    elif r < 0.25:
        base = rng.choice(GRANDFATHERED)
    else:
        base = random_tag(rng)
    if rng.random() < 0.6:
        q = rng.choice(["q", "Q"]) + "=" + (random_q(rng) if rng.random() < 0.5 else rng.choice(
            ["0", "1", "0.5", "0.9", "0.251", "1.0", "0.000", ".5", "1.", "0.001", "0.0001"]))
        sep = rng.choice([";", " ;", "; ", "\t;", ";;", ";"])
        base = base + sep + q
    if rng.random() < 0.05:
        base += ";" + rng.choice(["", "a", "ab", "level=1"])
    pad = rng.choice(["", "", " ", "\t", "  "])
    return pad + base + rng.choice(["", "", " ", "\t"])


def corpus(rng, quick):
    recs = []
    for h in BROWSER:
        recs.append((1, h.encode()))
    for t in TAGS + GRANDFATHERED + [g.upper() for g in GRANDFATHERED] + [g.swapcase() for g in GRANDFATHERED]:
        recs.append((2, t.encode()))
        recs.append((1, t.encode()))
        recs.append((3, t.encode()))
    # Every q-value up to four characters (five in the full run).
    for n in range(0, 5 if quick else 6):
        if quick and n == 4:
            pool = ("".join(rng.choice(Q_ALPHABET) for _ in range(4)) for _ in range(20000))
        else:
            pool = ("".join(p) for p in itertools.product(Q_ALPHABET, repeat=n))
        for qv in pool:
            recs.append((1, ("en;q=" + qv).encode()))
    if quick:
        for _ in range(20000):
            recs.append((1, ("ja;q=" + "".join(rng.choice(Q_ALPHABET) for _ in range(5))).encode()))
    for extra in ("inf", "INF", "+inf", "-inf", "nan", "NaN", "-nan", "infin", "Inf", " 0.5", "0.5 ", "0,5", "0.5;", "1e-0", "1e+0"):
        recs.append((1, ("en;q=" + extra).encode()))
    for n in range(1001):
        recs.append((1, ("en;q=%d.%03d" % (n // 1000, n % 1000)).encode()))
        recs.append((1, ("en;q=%de-3" % n).encode()))
    for _ in range(5000 if quick else 60000):
        recs.append((2, random_tag(rng).encode()))
    for _ in range(5000 if quick else 60000):
        k = rng.randrange(0, 7)
        h = rng.choice([",", ", ", " ,", ",,"]).join(random_item(rng) for _ in range(k))
        recs.append((1, h.encode()))
    # Byte mutations of browser headers, including bytes actix refuses.
    for h in BROWSER:
        b = h.encode()
        for i in range(len(b) + 1):
            for v in (b",", b";", b" ", b"\t", b"*", b"-", b"=", b"\x00", b"\x7f", b"\xc3", b"\n", b"q"):
                recs.append((1, b[:i] + v + b[i + 1:]))
                recs.append((1, b[:i] + v + b[i:]))
    # Unicode trimming of Language::from_tag.
    ws = ["", " ", "\t", "\n", "\x0b", "\x0c", "\r", "\x85", "\xa0", "\u1680", "\u2000", "\u200a", "\u200b", "\u2028",
          "\u2029", "\u202f", "\u205f", "\u3000", "\ufeff", "\x1c", "\u180e", "  \u3000 "]
    for t in ["en", "ja", "niu", "JA-jp", "x-a", "i-ami", "", "e", "en-"]:
        for a in ws:
            for b in ws:
                recs.append((3, (a + t + b).encode()))
    for _ in range(2000 if quick else 20000):
        t = random_tag(rng)
        recs.append((3, (rng.choice(ws) + t + rng.choice(ws)).encode()))
    # eq_ignore_case.
    words = [b"en", b"EN", b"eN", b"niu", b"NIU", b"ja", b"jA", b"e", b"", b"en-US", b"\xc3\xa9", b"@", b"[", b"`", b"{"]
    for a in words:
        for b in words:
            for start in range(0, 3):
                for end in range(0, len(a) + 2):
                    recs.append((4, bytes([start, end, len(b)]) + b + a))
    return recs


def encode_records(recs):
    out = bytearray()
    for mode, d in recs:
        assert len(d) < 65535
        out += bytes([mode]) + len(d).to_bytes(2, "big") + d
    return bytes(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    ap.add_argument("--show", type=int, default=10)
    args = ap.parse_args()
    if not os.path.exists(BINARY):
        sys.exit("build the harness first: $K --package conformance build")
    rng = random.Random(args.seed)
    recs = corpus(rng, args.quick)
    mismatches = 0
    kept = 0
    batch = 100000
    for i in range(0, len(recs), batch):
        part = recs[i:i + batch]
        p = subprocess.run([BINARY], input=encode_records(part), capture_output=True)
        if p.returncode != 0:
            sys.exit("harness exited with %d" % p.returncode)
        lines = p.stdout.decode().split("\n")[:-1]
        if len(lines) != len(part):
            sys.exit("harness printed %d lines for %d records" % (len(lines), len(part)))
        for (mode, d), got in zip(part, lines):
            want = ref_line(mode, d)
            if mode == 1:
                kept += want.count(",") // 5
            if got != want:
                mismatches += 1
                if mismatches <= args.show:
                    print("MISMATCH mode=%d input=%r\n  got  %s\n  want %s" % (mode, d, got, want))
    print("language_tags: %d records, %d items kept, %d mismatches" % (len(recs), kept, mismatches))
    sys.exit(1 if mismatches else 0)


if __name__ == "__main__":
    main()
