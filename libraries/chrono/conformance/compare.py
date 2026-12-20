#!/usr/bin/env python3.12
"""Differential check of libraries/chrono against a transcription of chrono 0.4.45
and against Python 3.12 datetime/calendar.

Builds nothing: run `kamotsu --package libraries/chrono/conformance build` first.
Usage: compare.py [--binary PATH] [--quick] [--seed N]

Every record goes to the Makoto harness and to `model_*`, a transcription of
the chrono 0.4.45 code each function ports (Hinnant's civil algorithms,
`write_rfc3339`, `TimeDelta`, `NaiveTime::overflowing_add_signed` and
`signed_duration_since`). Text records go to `chrono_*`, a line-by-line
transcription of chrono's `format/scan.rs`, `format/parse.rs` and
`format/parsed.rs` behind the four parse entries the services use
(`DateTime::parse_from_rfc3339`, `str::parse::<DateTime<Utc>>` and serde's
`Deserialize` of it, `NaiveDate::parse_from_str(s, "%Y-%m-%d")`,
`str::parse::<NaiveDate>`), which gives each refusal its `ParseErrorKind` and
`Display` text; the harness must print the same outcome, kind and text. The
earlier independent models (`model_strict`, `model_relaxed`,
`model_parse_date`) must agree with the transcription, and the transcription
and harness must give the chrono crate's own test expectations (read from its
sources in the cargo registry). The models are in turn checked against Python
wherever Python can say:

  * days: `date.fromordinal`, `isoweekday`, `calendar.isleap`,
    `calendar.monthrange` for years 1..=9999 (every day 1970..=2200 included);
  * instants: `datetime` + `timedelta` for local fields, `isoformat` for the
    Secs / Millis / Micros forms (years 1..=9999, no leap second);
  * strict parse: `datetime.fromisoformat` on every accepted input with year
    >= 1 and no leap second, after normalizing what Python spells
    differently (lowercase z, U+2212). Python refusing `z`, U+2212 or year 0
    and accepting what RFC 3339 does not (dates only, `+0530`, week dates)
    are deliberate differences and counted;
  * durations: `timedelta` arithmetic on microsecond-aligned values.

Leap seconds (nanoseconds >= 1e9), years beyond 1..=9999, nanosecond
precision and error kinds are checked against the transcription only: Python
has none of them. Text inputs are valid UTF-8 (Rust `&str`).
"""
import argparse
import calendar
import datetime as dt
import os
import random
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_BINARY = os.path.join(HERE, "target", "debug", "chrono_vectors")

SECS_MIN, SECS_MAX = -8334601228800, 8210266876799
DATE_DAY_MIN, DATE_DAY_MAX = -96465292, 95026236
CIVIL_DAY_MIN, CIVIL_DAY_MAX = -365243219528, 365241780837
YEAR_MIN, YEAR_MAX = -262143, 262142
I64_MIN, I64_MAX = -(1 << 63), (1 << 63) - 1
TD_MAX_SECS = I64_MAX // 1000
NS = 10 ** 9
EPOCH_ORDINAL = 719163
UTC_EPOCH = dt.datetime(1970, 1, 1, tzinfo=dt.timezone.utc)
WS = set("\t\n\x0b\x0c\r \x85\xa0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007"
         "\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000")


# ---------------------------------------------------------------- civil

def civil_from_days(z):
    z += 719468
    era = z // 146097
    doe = z - era * 146097
    yoe = (doe - doe // 1460 + doe // 36524 - doe // 146096) // 365
    doy = doe - (365 * yoe + yoe // 4 - yoe // 100)
    mp = (5 * doy + 2) // 153
    d = doy - (153 * mp + 2) // 5 + 1
    m = mp + 3 if mp < 10 else mp - 9
    return yoe + era * 400 + (1 if m <= 2 else 0), m, d


def days_from_civil(y, m, d):
    y -= 1 if m <= 2 else 0
    era = y // 400
    yoe = y - era * 400
    doy = (153 * (m - 3 if m > 2 else m + 9) + 2) // 5 + d - 1
    return era * 146097 + yoe * 365 + yoe // 4 - yoe // 100 + doy - 719468


def is_leap(y):
    return y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)


def month_len(y, m):
    return [31, 29 if is_leap(y) else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][m - 1]


def valid_date(y, m, d):
    return 1 <= m <= 12 and 1 <= d <= month_len(y, m)


def year_text(y):
    return "%04d" % y if 0 <= y <= 9999 else "%+05d" % y


def date_texts(y, m, d):
    if not -999999 <= y <= 999999:
        return "-", "-"
    return "%s-%02d-%02d" % (year_text(y), m, d), "%s%02d%02d" % (year_text(y), m, d)


def show_date(r):
    return "0" if r is None else "%d,%d,%d" % r


def model_day(day):
    out = ["D"]
    c = civil_from_days(day) if CIVIL_DAY_MIN <= day <= CIVIL_DAY_MAX else None
    out.append("%d %d %d" % c if c else "none none none")
    e = civil_from_days(day) if DATE_DAY_MIN <= day <= DATE_DAY_MAX else None
    out.append("%d %d %d" % e if e else "none none none")
    out.append(str((day + 3) % 7 + 1))
    if c is None:
        out.append("none")
        return " ".join(out)
    y, m, d = c
    out.append("1" if is_leap(y) else "0")
    out.append(str(month_len(y, m)))
    out.append(str(days_from_civil(y, m, d)))
    dash, compact = date_texts(y, m, d)
    out += [dash, compact]
    text = b"" if dash == "-" else dash.encode()
    p = model_parse_date(text)
    out.append(show_date(p))
    out.append(show_date(p if p is not None and date_texts(*p)[0].encode() == text else None))
    return " ".join(out)


def python_day_check(day, failures):
    """The model's civil fields against Python, for years 1..=9999."""
    ordinal = day + EPOCH_ORDINAL
    if not 1 <= ordinal <= dt.date.max.toordinal():
        return False
    p = dt.date.fromordinal(ordinal)
    y, m, d = civil_from_days(day)
    ok = ((p.year, p.month, p.day) == (y, m, d) and p.isoweekday() == (day + 3) % 7 + 1
          and calendar.isleap(y) == is_leap(y) and calendar.monthrange(y, m)[1] == month_len(y, m)
          and p.strftime("%m-%d") == "%02d-%02d" % (m, d)
          and p.isoformat() == "%04d-%02d-%02d" % (y, m, d))
    if not ok:
        failures.append("PYTHON DAY %d: %s vs %s" % (day, p, (y, m, d)))
    return True


# ---------------------------------------------------------------- instants

def valid_instant(s, n):
    return SECS_MIN <= s <= SECS_MAX and 0 <= n < 2 * NS and (n < NS or s % 60 == 59)


def local_fields(s, n, o):
    local = s + 60 * o
    day, sod = divmod(local, 86400)
    y, m, d = civil_from_days(day)
    return y, m, d, sod // 3600, sod % 3600 // 60, sod % 60, n


def rfc_text(f, o, form, z):
    y, m, d, h, mi, sec, n = f
    if n >= NS:
        sec += 1
        n -= NS
    t = "%s-%02d-%02dT%02d:%02d:%02d" % (year_text(y), m, d, h, mi, sec)
    if form == 1:
        t += ".%03d" % (n // 1000000)
    elif form == 2:
        t += ".%06d" % (n // 1000)
    elif form == 3:
        t += ".%09d" % n
    elif form == 4 and n:
        if n % 1000000 == 0:
            t += ".%03d" % (n // 1000000)
        elif n % 1000 == 0:
            t += ".%06d" % (n // 1000)
        else:
            t += ".%09d" % n
    if z and o == 0:
        return t + "Z"
    a = abs(o)
    return t + "%s%02d:%02d" % ("-" if o < 0 else "+", a // 60, a % 60)


def offset_of(off64):
    return off64 if -100000 <= off64 <= 100000 else 9999


def model_instant(s, n, off64):
    o = offset_of(off64)
    v = valid_instant(s, n)
    vo = -1439 <= o <= 1439
    out = ["I", "1" if v else "0"]
    out.append(str(s * 1000 + n // 1000000) if v else "none")
    out.append(str(s * 1000000 + n // 1000) if v else "none")
    out.append(str((s + 60 * o) // 86400) if v and vo else "none")
    if not (v and vo):
        out.append("none")
        return " ".join(out)
    f = local_fields(s, n, o)
    out += [str(x) for x in f]
    for z in (False, True):
        for form in range(5):
            out.append(rfc_text(f, o, form, z))
    return " ".join(out)


def python_instant_check(s, n, off64, failures):
    o = offset_of(off64)
    if not (valid_instant(s, n) and -1439 <= o <= 1439 and n < NS):
        return False
    try:
        tz = dt.timezone(dt.timedelta(minutes=o))
        p = (UTC_EPOCH + dt.timedelta(seconds=s, microseconds=n // 1000)).astimezone(tz)
    except OverflowError:
        return False
    f = local_fields(s, n, o)
    want = (p.year, p.month, p.day, p.hour, p.minute, p.second)
    if want != f[:6]:
        failures.append("PYTHON INSTANT %d %d %d: %s vs %s" % (s, n, o, want, f[:6]))
    for form, spec in ((0, "seconds"), (1, "milliseconds"), (2, "microseconds")):
        if rfc_text(f, o, form, False) != p.isoformat(timespec=spec):
            failures.append("PYTHON ISOFORMAT %d %d %d %s" % (s, n, o, spec))
    return True


# ---------------------------------------------------------------- parsers

def model_strict(b):
    if len(b) < 19:
        return None

    def dig(i):
        return b[i] - 48 if 48 <= b[i] <= 57 else None

    ds = [dig(i) for i in (0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18)]
    if None in ds or b[4] != 45 or b[7] != 45 or b[13] != 58 or b[16] != 58:
        return None
    if b[10] not in b"tT ":
        return None
    y = ds[0] * 1000 + ds[1] * 100 + ds[2] * 10 + ds[3]
    mo, d, h, mi, sec = (ds[4] * 10 + ds[5], ds[6] * 10 + ds[7], ds[8] * 10 + ds[9],
                         ds[10] * 10 + ds[11], ds[12] * 10 + ds[13])
    if not valid_date(y, mo, d):
        return None
    extra = 0
    if sec == 60:
        sec, extra = 59, NS
    i = 19
    nano = extra
    if i < len(b) and b[i] == 0x2E:
        j = 20
        while j < len(b) and j - 20 < 9 and 48 <= b[j] <= 57:
            j += 1
        k = j - 20
        if k == 0:
            return None
        nano += int(b[20:j]) * 10 ** (9 - k)
        while j < len(b) and 48 <= b[j] <= 57:
            j += 1
        i = j
    if not (h < 24 and mi < 60 and sec < 60 and nano < 2 * NS and (nano < NS or sec == 59)):
        return None
    off = model_offset(b, i, relaxed=False)
    if off is None or off[1] != len(b):
        return None
    minutes = off[0]
    if abs(minutes) > 1439:
        return None
    secs = days_from_civil(y, mo, d) * 86400 + h * 3600 + mi * 60 + sec - 60 * minutes
    return secs, nano, minutes


def model_offset(b, i, relaxed):
    """scan::timezone_offset(_, colon or colon_or_space, zulu, no missing minutes, minus sign)."""
    if i >= len(b):
        return None
    if b[i] in b"Zz":
        return 0, i + 1
    if b[i] == 0x2B:
        neg, j = False, i + 1
    elif b[i] == 0x2D:
        neg, j = True, i + 1
    elif b[i:i + 3] == "\u2212".encode():
        neg, j = True, i + 3
    else:
        return None
    if len(b) - j < 2 or not (48 <= b[j] <= 57 and 48 <= b[j + 1] <= 57):
        return None
    hours = (b[j] - 48) * 10 + b[j + 1] - 48
    j += 2
    if relaxed:
        j = skip_colon_ws(b, j)
    else:
        if j >= len(b) or b[j] != 0x3A:
            return None
        j += 1
    if len(b) - j < 2 or not (48 <= b[j] <= 53 and 48 <= b[j + 1] <= 57):
        return None
    total = hours * 60 + (b[j] - 48) * 10 + b[j + 1] - 48
    return (-total if neg else total), j + 2


def ws_len(b, i):
    if i >= len(b):
        return 0
    for k in (1, 2, 3):
        try:
            ch = b[i:i + k].decode()
        except UnicodeDecodeError:
            continue
        return k if len(ch) == 1 and ch in WS else 0
    return 0


def skip_ws(b, i):
    while True:
        k = ws_len(b, i)
        if k == 0:
            return i
        i += k


def skip_colon_ws(b, i):
    while i < len(b):
        if b[i] == 0x3A:
            i += 1
            continue
        k = ws_len(b, i)
        if k == 0:
            return i
        i += k
    return i


def number(b, i, mx):
    j = i
    while j < len(b) and j - i < mx and 48 <= b[j] <= 57:
        j += 1
    if j == i:
        return None
    return int(b[i:j]), j


def year_item(b, i):
    i = skip_ws(b, i)
    if i < len(b) and b[i] in b"+-":
        r = number(b, i + 1, 1 << 30)
        if r is None:
            return None
        v = -r[0] if b[i] == 0x2D else r[0]
        if v < I64_MIN or v > I64_MAX:
            return None  # scan::number overflow
        return v, r[1]
    return number(b, i, 4)


def field2(b, i):
    return number(b, skip_ws(b, i), 2)


def lit(b, i, c):
    return i < len(b) and b[i] == c


def model_relaxed(b):
    y = year_item(b, 0)
    if y is None:
        return None
    i = skip_ws(b, y[1])
    if not lit(b, i, 0x2D):
        return None
    mo = field2(b, i + 1)
    if mo is None:
        return None
    i = skip_ws(b, mo[1])
    if not lit(b, i, 0x2D):
        return None
    da = field2(b, i + 1)
    if da is None:
        return None
    i = da[1]
    if not (i < len(b) and b[i] in b"tT "):
        return None
    hh = field2(b, i + 1)
    if hh is None:
        return None
    i = skip_ws(b, hh[1])
    if not lit(b, i, 0x3A):
        return None
    mi = field2(b, i + 1)
    if mi is None:
        return None
    i = skip_ws(b, mi[1])
    if not lit(b, i, 0x3A):
        return None
    se = field2(b, i + 1)
    if se is None:
        return None
    i = se[1]
    nano = 0
    if lit(b, i, 0x2E):
        j = i + 1
        while j < len(b) and j - (i + 1) < 9 and 48 <= b[j] <= 57:
            j += 1
        k = j - (i + 1)
        if k == 0:
            return None
        nano = int(b[i + 1:j]) * 10 ** (9 - k)
        while j < len(b) and 48 <= b[j] <= 57:
            j += 1
        i = j
    i = skip_ws(b, i)
    if len(b) - i >= 3 and b[i:i + 3].lower() == b"utc":
        minutes, i = 0, i + 3
    else:
        off = model_offset(b, i, relaxed=True)
        if off is None:
            return None
        minutes, i = off
    if skip_ws(b, i) != len(b):
        return None
    year, month, day = y[0], mo[0], da[0]
    hour, minute, second = hh[0], mi[0], se[0]
    if not (-(1 << 31) <= year < (1 << 31)):
        return None
    if not (1 <= month <= 12 and 1 <= day <= 31 and hour <= 23 and minute <= 59 and second <= 60):
        return None
    if abs(minutes) > 1439 or not YEAR_MIN <= year <= YEAR_MAX or not valid_date(year, month, day):
        return None
    if second == 60:
        second, nano = 59, nano + NS
    secs = days_from_civil(year, month, day) * 86400 + hour * 3600 + minute * 60 + second - 60 * minutes
    if not SECS_MIN <= secs <= SECS_MAX:
        return None
    return secs, nano, minutes


def model_parse_date(b):
    y = year_item(b, 0)
    if y is None or not lit(b, y[1], 0x2D):
        return None
    mo = field2(b, y[1] + 1)
    if mo is None or not lit(b, mo[1], 0x2D):
        return None
    da = field2(b, mo[1] + 1)
    if da is None or da[1] != len(b):
        return None
    year, month, day = y[0], mo[0], da[0]
    if not (-(1 << 31) <= year < (1 << 31)) or not (1 <= month <= 12 and 1 <= day <= 31):
        return None
    if not YEAR_MIN <= year <= YEAR_MAX or not valid_date(year, month, day):
        return None
    return year, month, day


def show_parsed(r):
    return "0" if r is None else "%d,%d,%d" % r


def python_strict_check(b, diffs, failures):
    r = model_strict(b)
    text = b.decode()
    try:
        p = dt.datetime.fromisoformat(text)
    except ValueError:
        p = None
    if r is None:
        if p is not None and p.tzinfo is not None:
            diffs["python-accepts-non-rfc3339"] += 1
        elif p is not None:
            diffs["python-accepts-non-rfc3339"] += 1
        return
    secs, nano, minutes = r
    if nano >= NS:
        diffs["leap-second"] += 1
        return
    if text[:4] == "0000":
        diffs["year-0"] += 1
        return
    norm = text
    if norm[-1] == "z":
        norm = norm[:-1] + "Z"
    norm = norm.replace("\u2212", "-")
    if norm != text:
        if p is None:
            diffs["z-or-minus-sign"] += 1
        try:
            p = dt.datetime.fromisoformat(norm)
        except ValueError:
            p = None
    if p is None:
        failures.append("STRICT ACCEPTS, PYTHON REFUSES %r" % text)
        return
    try:
        delta = p - UTC_EPOCH
    except OverflowError:
        return
    got = delta.days * 86400 + delta.seconds
    if got != secs or delta.microseconds != nano // 1000 or p.utcoffset() != dt.timedelta(minutes=minutes):
        failures.append("STRICT VALUE vs PYTHON %r: %s vs %s" % (text, r, (got, delta.microseconds)))


# ---------------------------------------------------------------- chrono 0.4.45 transcription
#
# A line-by-line transcription of the chrono 0.4.45 code behind every parse
# entry the services use, with chrono's error kinds: `format/scan.rs`
# (`number`, `nanosecond`, `char`, `colon_or_space`, `timezone_offset`),
# `format/parse.rs` (`parse`, `parse_internal` for the items these entries
# use, `parse_rfc3339`, `parse_rfc3339_relaxed`, `FromStr for
# DateTime<FixedOffset>`) and `format/parsed.rs` (the setters,
# `set_if_consistent`, `to_naive_date`, `to_naive_time`,
# `to_naive_datetime_with_offset`, `to_datetime`). Strings are the UTF-8
# bytes, as chrono's `&str`; `str` operations decode characters where chrono
# does (`trim_start`, `chars().next()`), byte operations stay bytes.
# `model_*` above are the earlier, independent models; the two must agree.

CHRONO_SRC = os.path.expanduser(
    "~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.45/src")
OUT_OF_RANGE, IMPOSSIBLE, NOT_ENOUGH, INVALID, TOO_SHORT, TOO_LONG, BAD_FORMAT = range(1, 8)
KIND_BY_NAME = {"OUT_OF_RANGE": OUT_OF_RANGE, "IMPOSSIBLE": IMPOSSIBLE, "NOT_ENOUGH": NOT_ENOUGH,
                "INVALID": INVALID, "TOO_SHORT": TOO_SHORT, "TOO_LONG": TOO_LONG,
                "BAD_FORMAT": BAD_FORMAT}
# `impl fmt::Display for ParseError` (format/mod.rs)
KIND_TEXT = {0: "", OUT_OF_RANGE: "input is out of range",
             IMPOSSIBLE: "no possible date and time matching input",
             NOT_ENOUGH: "input is not enough for unique date and time",
             INVALID: "input contains invalid characters", TOO_SHORT: "premature end of input",
             TOO_LONG: "trailing input", BAD_FORMAT: "bad or unsupported format string"}
USIZE_MAX = (1 << 64) - 1


class PErr(Exception):
    def __init__(self, kind):
        super().__init__(kind)
        self.kind = kind


def first_char(s):
    b0 = s[0]
    n = 1 if b0 < 0x80 else 2 if b0 < 0xE0 else 3 if b0 < 0xF0 else 4
    return s[:n].decode(), n


def trim_start_matches(s, pred):
    while s:
        ch, n = first_char(s)
        if not pred(ch):
            break
        s = s[n:]
    return s


def trim_start(s):
    """`str::trim_start`: Unicode White_Space (`char::is_whitespace`)."""
    return trim_start_matches(s, lambda c: c in WS)


def is_ascii_digit(c):
    return 48 <= c <= 57


def scan_number(s, mn, mx):
    assert mn <= mx
    if len(s) < mn:
        raise PErr(TOO_SHORT)
    n = 0
    for i, c in enumerate(s[:mx]):
        if not is_ascii_digit(c):
            if i < mn:
                raise PErr(INVALID)
            return s[i:], n
        n = n * 10 + (c - 48)  # checked_mul(10).and_then(checked_add)
        if n > I64_MAX:
            raise PErr(OUT_OF_RANGE)
    return s[min(mx, len(s)):], n


NANO_SCALE = [0, 100_000_000, 10_000_000, 1_000_000, 100_000, 10_000, 1_000, 100, 10, 1]


def scan_nanosecond(s):
    origlen = len(s)
    s, v = scan_number(s, 1, 9)
    assert v <= 0xFFFFFFFF  # u32::try_from(v).expect(..)
    consumed = origlen - len(s)
    v = v * NANO_SCALE[consumed]
    if v > 0xFFFFFFFF:  # checked_mul on u32
        raise PErr(OUT_OF_RANGE)
    s = trim_start_matches(s, lambda c: "0" <= c <= "9")
    return s, v


def scan_char(s, c1):
    if not s:
        raise PErr(TOO_SHORT)
    if s[0] == c1:
        return s[1:]
    raise PErr(INVALID)


def scan_colon_or_space(s):
    return trim_start_matches(s, lambda c: c == ":" or c in WS)


def scan_timezone_offset(s, consume_colon, allow_zulu, allow_missing_minutes, allow_tz_minus_sign):
    if allow_zulu and s[:1] in (b"Z", b"z"):
        return s[1:], 0

    def digits(t):
        if len(t) < 2:
            raise PErr(TOO_SHORT)
        return t[0], t[1]

    if not s:
        raise PErr(TOO_SHORT)
    ch, _ = first_char(s)
    if ch == "+":
        s, negative = s[1:], False
    elif ch == "-":
        s, negative = s[1:], True
    elif ch == "\u2212":
        if not allow_tz_minus_sign:
            raise PErr(INVALID)
        s, negative = s[3:], True
    else:
        raise PErr(INVALID)
    h1, h2 = digits(s)
    if is_ascii_digit(h1) and is_ascii_digit(h2):
        hours = (h1 - 48) * 10 + (h2 - 48)
    else:
        raise PErr(INVALID)
    s = s[2:]
    s = consume_colon(s)
    if len(s) >= 2:  # `if let Ok(ds) = digits(s)`
        m1, m2 = s[0], s[1]
        if 48 <= m1 <= 53 and is_ascii_digit(m2):
            minutes = (m1 - 48) * 10 + (m2 - 48)
        elif 54 <= m1 <= 57 and is_ascii_digit(m2):
            raise PErr(OUT_OF_RANGE)
        else:
            raise PErr(INVALID)
    elif allow_missing_minutes:
        minutes = 0
    else:
        raise PErr(TOO_SHORT)
    if len(s) >= 2:
        s = s[2:]
    elif len(s) == 0:
        pass
    else:
        raise PErr(TOO_SHORT)
    seconds = hours * 3600 + minutes * 60
    return s, (-seconds if negative else seconds)


def date_ok(y, m, d):
    """`NaiveDate::from_ymd_opt` is `Some`."""
    return YEAR_MIN <= y <= YEAR_MAX and valid_date(y, m, d)


def time_ok(hour, minute, sec, nano):
    """`NaiveTime::from_hms_nano_opt` is `Some`."""
    return not ((hour >= 24 or minute >= 60 or sec >= 60) or (nano >= NS and sec != 59)
                or nano >= 2 * NS)


class Parsed:
    """`format::Parsed`, the fields the items below can set."""

    def __init__(self):
        self.f = {}

    def _set(self, name, new):  # set_if_consistent
        old = self.f.get(name)
        if old is not None and old != new:
            raise PErr(IMPOSSIBLE)
        self.f[name] = new

    def set_year(self, v):
        if not -(1 << 31) <= v < (1 << 31):
            raise PErr(OUT_OF_RANGE)
        self._set("year", v)

    def set_month(self, v):
        if not 1 <= v <= 12:
            raise PErr(OUT_OF_RANGE)
        self._set("month", v)

    def set_day(self, v):
        if not 1 <= v <= 31:
            raise PErr(OUT_OF_RANGE)
        self._set("day", v)

    def set_hour(self, v):
        if 0 <= v <= 11:
            div, mod = 0, v
        elif 12 <= v <= 23:
            div, mod = 1, v - 12
        else:
            raise PErr(OUT_OF_RANGE)
        self._set("hour_div_12", div)
        self._set("hour_mod_12", mod)

    def set_minute(self, v):
        if not 0 <= v <= 59:
            raise PErr(OUT_OF_RANGE)
        self._set("minute", v)

    def set_second(self, v):
        if not 0 <= v <= 60:
            raise PErr(OUT_OF_RANGE)
        self._set("second", v)

    def set_nanosecond(self, v):
        if not 0 <= v <= 999_999_999:
            raise PErr(OUT_OF_RANGE)
        self._set("nanosecond", v)

    def set_offset(self, v):
        if not -(1 << 31) <= v < (1 << 31):
            raise PErr(OUT_OF_RANGE)
        self._set("offset", v)

    def to_naive_date(self):
        # resolve_year(year, None, None) is `year`; no ISO-year, ordinal, week or
        # quarter field can be set by these items, so only the first arm applies
        # and both verify_* closures hold.
        y, m, d = self.f.get("year"), self.f.get("month"), self.f.get("day")
        if y is not None and m is not None and d is not None:
            if not date_ok(y, m, d):
                raise PErr(OUT_OF_RANGE)
            return y, m, d
        raise PErr(NOT_ENOUGH)

    def to_naive_time(self):
        hd = self.f.get("hour_div_12")
        if hd is None:
            raise PErr(NOT_ENOUGH)
        if not 0 <= hd <= 1:
            raise PErr(OUT_OF_RANGE)
        hm = self.f.get("hour_mod_12")
        if hm is None:
            raise PErr(NOT_ENOUGH)
        if not 0 <= hm <= 11:
            raise PErr(OUT_OF_RANGE)
        hour = hd * 12 + hm
        minute = self.f.get("minute")
        if minute is None:
            raise PErr(NOT_ENOUGH)
        if not 0 <= minute <= 59:
            raise PErr(OUT_OF_RANGE)
        sv = self.f.get("second", 0)
        if 0 <= sv <= 59:
            second, nano = sv, 0
        elif sv == 60:
            second, nano = 59, NS
        else:
            raise PErr(OUT_OF_RANGE)
        nv = self.f.get("nanosecond")
        if nv is not None:
            if 0 <= nv <= 999_999_999:
                if "second" not in self.f:
                    raise PErr(NOT_ENOUGH)
                nano += nv
            else:
                raise PErr(OUT_OF_RANGE)
        if not time_ok(hour, minute, second, nano):
            raise PErr(OUT_OF_RANGE)
        return hour, minute, second, nano

    def to_naive_datetime_with_offset(self, offset):
        assert "timestamp" not in self.f  # no item here sets it
        try:
            date = self.to_naive_date()
            de = None
        except PErr as e:
            date, de = None, e
        try:
            time = self.to_naive_time()
            te = None
        except PErr as e:
            time, te = None, e
        if de is None and te is None:
            return date, time
        if de is not None:
            raise de
        raise te

    def to_datetime(self):
        if "offset" in self.f:
            offset = self.f["offset"]
        else:
            raise PErr(NOT_ENOUGH)
        (y, m, d), (hh, mi, ss, nano) = self.to_naive_datetime_with_offset(offset)
        if not -86400 < offset < 86400:  # FixedOffset::east_opt
            raise PErr(OUT_OF_RANGE)
        utc = days_from_civil(y, m, d) * 86400 + hh * 3600 + mi * 60 + ss - offset
        if not SECS_MIN <= utc <= SECS_MAX:  # from_local_datetime: MappedLocalTime::None
            raise PErr(IMPOSSIBLE)
        return utc, nano, offset // 60


# Items: ("lit", bytes) Literal, ("space",) Space, ("num", name) Numeric,
# ("fixed", name) Fixed. The numeric table of parse_internal, for the numerics
# these entries use: name -> (width, signed, setter).
NUMERIC = {
    "Year": (4, True, Parsed.set_year),
    "Month": (2, False, Parsed.set_month),
    "Day": (2, False, Parsed.set_day),
    "Hour": (2, False, Parsed.set_hour),
    "Minute": (2, False, Parsed.set_minute),
    "Second": (2, False, Parsed.set_second),
    "Nanosecond": (9, False, Parsed.set_nanosecond),
}
TZ_FIXED = {
    "TimezoneOffsetColon": (False, False), "TimezoneOffsetDoubleColon": (False, False),
    "TimezoneOffsetTripleColon": (False, False), "TimezoneOffset": (False, False),
    "TimezoneOffsetColonZ": (True, False), "TimezoneOffsetZ": (True, False),
    "TimezoneOffsetPermissive": (True, True),
}
FIXED = {"Nanosecond", "RFC3339"} | set(TZ_FIXED)


def parse_internal(parsed, s, items):
    for item in items:
        if item[0] == "lit":
            prefix = item[1]
            if len(s) < len(prefix):
                raise PErr(TOO_SHORT)
            if not s.startswith(prefix):
                raise PErr(INVALID)
            s = s[len(prefix):]
        elif item[0] == "space":
            s = trim_start(s)
        elif item[0] == "num":
            width, signed, setter = NUMERIC[item[1]]
            s = trim_start(s)
            if signed:
                if s.startswith(b"-"):
                    s, v = scan_number(s[1:], 1, USIZE_MAX)
                    v = 0 - v  # 0i64.checked_sub(v): v >= 0 never overflows
                elif s.startswith(b"+"):
                    s, v = scan_number(s[1:], 1, USIZE_MAX)
                else:
                    s, v = scan_number(s, 1, width)
            else:
                s, v = scan_number(s, 1, width)
            setter(parsed, v)
        elif item[0] == "fixed" and item[1] == "Nanosecond":
            if s.startswith(b"."):
                s, nano = scan_nanosecond(s[1:])
                parsed.set_nanosecond(nano)
        elif item[0] == "fixed" and item[1] in TZ_FIXED:
            zulu, missing = TZ_FIXED[item[1]]
            s, off = scan_timezone_offset(trim_start(s), scan_colon_or_space, zulu, missing, True)
            parsed.set_offset(off)
        elif item[0] == "fixed" and item[1] == "RFC3339":
            s = parse_rfc3339_relaxed(parsed, s)
        else:
            raise NotImplementedError(item)
    return s


def chrono_parse(parsed, s, items):
    rest = parse_internal(parsed, s, items)
    if rest != b"":
        raise PErr(TOO_LONG)


DATE_ITEMS = [("num", "Year"), ("space",), ("lit", b"-"), ("num", "Month"), ("space",),
              ("lit", b"-"), ("num", "Day")]
TIME_ITEMS = [("num", "Hour"), ("space",), ("lit", b":"), ("num", "Minute"), ("space",),
              ("lit", b":"), ("num", "Second"), ("fixed", "Nanosecond"), ("space",)]
# StrftimeItems::new("%Y-%m-%d") (format/strftime.rs): %Y, %m, %d are
# Numeric(Year | Month | Day, Pad::Zero); "-" is Literal("-").
YMD_ITEMS = [("num", "Year"), ("lit", b"-"), ("num", "Month"), ("lit", b"-"), ("num", "Day")]
# `impl str::FromStr for NaiveDate` (naive/date/mod.rs)
NAIVE_DATE_ITEMS = [("num", "Year"), ("space",), ("lit", b"-"), ("num", "Month"), ("space",),
                    ("lit", b"-"), ("num", "Day"), ("space",)]


def parse_rfc3339_relaxed(parsed, s):
    s = parse_internal(parsed, s, DATE_ITEMS)
    if not s:
        raise PErr(TOO_SHORT)
    if s[0] in b"tT ":
        s = s[1:]
    else:
        raise PErr(INVALID)
    s = parse_internal(parsed, s, TIME_ITEMS)
    s = trim_start(s)
    if len(s) >= 3 and s[:3].lower() == b"utc":
        s, offset = s[3:], 0
    else:
        s, offset = scan_timezone_offset(s, scan_colon_or_space, True, False, True)
    parsed.set_offset(offset)
    return s


def chrono_rfc3339(s):
    """`DateTime::parse_from_rfc3339` (format/parse.rs `parse_rfc3339`)."""
    if len(s) < 19:
        raise PErr(TOO_SHORT)
    fixed = s[:19]

    def digit(i):
        if is_ascii_digit(fixed[i]):
            return fixed[i] - 48
        raise PErr(INVALID)

    year = digit(0) * 1000 + digit(1) * 100 + digit(2) * 10 + digit(3)
    if s[4] != 0x2D:
        raise PErr(INVALID)
    month = digit(5) * 10 + digit(6)
    if s[7] != 0x2D:
        raise PErr(INVALID)
    day = digit(8) * 10 + digit(9)
    if not date_ok(year, month, day):
        raise PErr(OUT_OF_RANGE)
    if s[10] not in b"tT ":
        raise PErr(INVALID)
    hour = digit(11) * 10 + digit(12)
    if s[13] != 0x3A:
        raise PErr(INVALID)
    minute = digit(14) * 10 + digit(15)
    if s[16] != 0x3A:
        raise PErr(INVALID)
    sec = digit(17) * 10 + digit(18)
    sec, extra = (59, NS) if sec == 60 else (sec, 0)
    if len(s) > 19 and s[19] == 0x2E:
        s, nanosecond = scan_nanosecond(s[20:])
        nano = extra + nanosecond
    else:
        s = s[19:]
        nano = extra
    if not time_ok(hour, minute, sec, nano):
        raise PErr(OUT_OF_RANGE)
    s, offset = scan_timezone_offset(s, lambda t: scan_char(t, 0x3A), True, False, True)
    if s:
        raise PErr(TOO_LONG)
    if not -86400 < offset < 86400:
        raise PErr(OUT_OF_RANGE)
    utc = days_from_civil(year, month, day) * 86400 + hour * 3600 + minute * 60 + sec - offset
    assert SECS_MIN <= utc <= SECS_MAX, "unreachable!() in parse_rfc3339"
    return utc, nano, offset // 60


def chrono_datetime_from_str(s):
    """`FromStr for DateTime<FixedOffset>` (and `DateTime<Utc>`, serde)."""
    parsed = Parsed()
    s = parse_rfc3339_relaxed(parsed, s)
    if trim_start(s):
        raise PErr(TOO_LONG)
    return parsed.to_datetime()


def chrono_date_parse_from_str(s):
    """`NaiveDate::parse_from_str(s, "%Y-%m-%d")`."""
    parsed = Parsed()
    chrono_parse(parsed, s, YMD_ITEMS)
    return parsed.to_naive_date()


def chrono_date_from_str(s):
    """`FromStr for NaiveDate` (serde's `Deserialize`)."""
    parsed = Parsed()
    chrono_parse(parsed, s, NAIVE_DATE_ITEMS)
    return parsed.to_naive_date()


def outcome(fn, s):
    try:
        return 0, fn(s)
    except PErr as e:
        return e.kind, None


def show_outcome(r):
    return "0" if r[0] else "%d,%d,%d" % r[1]


def show_kind(r):
    return "%d|%s|" % (r[0], KIND_TEXT[r[0]])


def chrono_outcomes(b):
    return (outcome(chrono_rfc3339, b), outcome(chrono_datetime_from_str, b),
            outcome(chrono_date_parse_from_str, b), outcome(chrono_date_from_str, b))


def model_text(b):
    st, rl, da, dr = chrono_outcomes(b)
    return "P %s %s %s %s %s %s %s %s 44" % (
        show_outcome(st), show_outcome(rl), show_outcome(da), show_outcome(dr),
        show_kind(st), show_kind(rl), show_kind(da), show_kind(dr))


def models_agree(b, failures):
    """The earlier independent models against the transcription."""
    st, rl, da, _ = chrono_outcomes(b)
    for name, old, new in (("strict", model_strict(b), st), ("relaxed", model_relaxed(b), rl),
                           ("%Y-%m-%d", model_parse_date(b), da)):
        if old != new[1]:
            failures.append("MODEL %s vs TRANSCRIPTION %r: %s vs %s" % (name, b, old, new))


# ---------------------------------------------------------------- known answers
#
# The crate's own test expectations, read from the chrono 0.4.45 sources in the
# cargo registry. Parser level (entries the services call): checked on the
# harness and on the transcription. Item level (`check`/`parses` in
# format/parse.rs tests): checked on the transcription for the items it has;
# tests with other items (names, AM/PM, ordinals, timestamps, ...) are counted
# as skipped.

def rust_unescape(lit):
    """The value of a Rust string literal (with quotes), as UTF-8 bytes."""
    if lit.startswith("r"):
        body = lit[lit.index('"') + 1:lit.rindex('"')]
        return body.encode()
    body = lit[1:-1]
    out, i = [], 0
    while i < len(body):
        c = body[i]
        if c != "\\":
            out.append(c)
            i += 1
            continue
        e = body[i + 1]
        if e == "u":
            j = body.index("}", i)
            out.append(chr(int(body[i + 3:j], 16)))
            i = j + 1
        elif e == "x":
            out.append(chr(int(body[i + 2:i + 4], 16)))
            i += 4
        elif e == "\n":
            i += 2
            while i < len(body) and body[i] in " \t\n\r":
                i += 1
        else:
            out.append({"n": "\n", "r": "\r", "t": "\t", "\\": "\\", "0": "\0", "'": "'",
                        '"': '"'}[e])
            i += 2
    return "".join(out).encode()


def lex_call(src, start):
    """From an opening parenthesis at start: the top-level arguments and the end."""
    depth, i, args, cur = 0, start, [], []
    while True:
        c = src[i]
        if c == '"' or (c == "r" and src[i + 1] in '"#' and not (src[i - 1].isalnum() or src[i - 1] == "_")):
            j = i
            if c == "r":
                hashes = 0
                j += 1
                while src[j] == "#":
                    hashes += 1
                    j += 1
                end = src.index('"' + "#" * hashes, j + 1)
                k = end + 1 + hashes
            else:
                k = i + 1
                while src[k] != '"':
                    k += 2 if src[k] == "\\" else 1
                k += 1
            cur.append(src[i:k])
            i = k
            continue
        if c == "/" and src[i + 1] == "/":
            i = src.index("\n", i)
            continue
        if c in "([{":
            depth += 1
            if depth > 1:
                cur.append(c)
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                args.append("".join(cur).strip())
                return [a for a in args if a], i + 1
            cur.append(c)
        elif c == "," and depth == 1:
            args.append("".join(cur).strip())
            cur = []
        else:
            cur.append(c)
        i += 1


def split_top(text):
    parts, depth, cur, i = [], 0, [], 0
    while i < len(text):
        c = text[i]
        if c == '"':
            k = i + 1
            while text[k] != '"':
                k += 2 if text[k] == "\\" else 1
            cur.append(text[i:k + 1])
            i = k + 1
            continue
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if c == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(c)
        i += 1
    if "".join(cur).strip():
        parts.append("".join(cur).strip())
    return parts


def item_of(text):
    text = text.replace("Item::", "").replace("Fixed::", "")
    m = re.fullmatch(r'(Space|Literal)\((r?".*")\)', text, re.S)
    if m:
        return ("space",) if m.group(1) == "Space" else ("lit", rust_unescape(m.group(2)))
    m = re.fullmatch(r"nums?0?\((\w+)\)", text)
    if m and m.group(1) in NUMERIC:
        return ("num", m.group(1))
    m = re.fullmatch(r"(?:internal_)?fixed\((\w+)\)", text)
    if m and m.group(1) in FIXED:
        return ("fixed", m.group(1))
    return None


PARSED_FIELDS = {"year", "month", "day", "hour_div_12", "hour_mod_12", "minute", "second",
                 "nanosecond", "offset"}


def item_known_answers():
    src = open(os.path.join(CHRONO_SRC, "format", "parse.rs"), encoding="utf-8").read()
    lo = src.index("fn test_parse_whitespace_and_literal")
    hi = src.index("fn test_rfc2822")
    used, skipped, failures = 0, 0, []
    for m in re.finditer(r"(?<![\w.])(check|parses)\(", src[lo:hi]):
        args, _ = lex_call(src, lo + m.end() - 1)
        if not args[0].startswith(('"', 'r"')):
            continue  # the helper definitions
        s = rust_unescape(args[0])
        raw_items = split_top(args[1].strip()[2:-1]) if args[1].strip() != "&[]" else []
        items = [item_of(t) for t in raw_items]
        if None in items:
            skipped += 1
            continue
        if m.group(1) == "parses":
            want = ("ok", None)
        elif args[2].startswith("Err("):
            want = ("err", KIND_BY_NAME[args[2][4:-1].strip()])
        else:
            inner = args[2][len("parsed!("):-1]
            fields = {}
            for kv in split_top(inner):
                k, v = kv.split(":", 1)
                fields[k.strip()] = int(v.strip().replace("_", ""))
            if not set(fields) <= PARSED_FIELDS:
                skipped += 1
                continue
            want = ("ok", fields)
        parsed = Parsed()
        try:
            chrono_parse(parsed, s, items)
            got = ("ok", dict(parsed.f))
        except PErr as e:
            got = ("err", e.kind)
        used += 1
        if got[0] != want[0] or (want[1] is not None and got[1] != want[1]):
            failures.append("KNOWN ANSWER (items) %r %s: transcription %s, chrono test %s" % (
                s, raw_items, got, want))
    return used, skipped, failures


def fixed_secs(y, mo, d, h, mi, s, off_secs):
    return days_from_civil(y, mo, d) * 86400 + h * 3600 + mi * 60 + s - off_secs


def entry_known_answers():
    """[(entry, input, (kind or None for any error, value or None))]: entry is
    one of "strict", "relaxed", "date", "date_relaxed"."""
    cases = []
    parse_rs = open(os.path.join(CHRONO_SRC, "format", "parse.rs"), encoding="utf-8").read()
    body = parse_rs[parse_rs.index("fn test_rfc3339()"):parse_rs.index("fn test_issue_1010")]
    for m in re.finditer(r'\(\s*("(?:[^"\\]|\\.)*"),\s*(Ok\(ymd_hmsn\(([^)]*)\)\)|Err\((\w+)\))', body):
        s = rust_unescape(m.group(1))
        if m.group(4):
            cases.append(("strict", s, (KIND_BY_NAME[m.group(4)], None)))
        else:
            y, mo, d, h, mi, sec, nano, off = [int(x.replace("_", "")) for x in m.group(3).split(",")]
            cases.append(("strict", s, (0, (fixed_secs(y, mo, d, h, mi, sec, off * 3600), nano, off * 60))))
    tests = open(os.path.join(CHRONO_SRC, "datetime", "tests.rs"), encoding="utf-8").read()
    body = tests[tests.index("fn test_datetime_rfc3339()"):tests.index("fn test_rfc3339_opts()")]
    offs = {"edt5": 5 * 3600, "edt0": 0}
    scale = {"ymdhms": None, "ymdhms_milli": 1_000_000, "ymdhms_micro": 1000, "ymdhms_nano": 1}
    for m in re.finditer(r'DateTime::parse_from_rfc3339\(("(?:[^"\\]|\\.)*")\),\s*Ok\((ymdhms\w*)\(&(\w+),\s*([^)]*)\)\)', body):
        s, fn, off = rust_unescape(m.group(1)), m.group(2), offs[m.group(3)]
        v = [int(x.replace("_", "")) for x in m.group(4).split(",")]
        frac = 0 if scale[fn] is None else v[6] * scale[fn]  # with_nanosecond(frac)
        cases.append(("strict", s, (0, (fixed_secs(v[0], v[1], v[2], v[3], v[4], v[5], off), frac,
                                        off // 60))))
    for m in re.finditer(r'assert!\(DateTime::parse_from_rfc3339\(("(?:[^"\\]|\\.)*")\)\.is_err\(\)\)', body):
        cases.append(("strict", rust_unescape(m.group(1)), (None, None)))
    body = tests[tests.index("fn test_datetime_from_str()"):tests.index("fn test_parse_datetime_utc()")]
    for stmt in re.split(r"\n    assert", body):
        m = re.search(r'("(?:[^"\\]|\\.)*")\.parse::<DateTime<(\w+)>>\(\)', stmt)
        if not m:
            continue
        s = rust_unescape(m.group(1))
        if ".is_err()" in stmt:
            cases.append(("relaxed", s, (None, None)))
            continue
        ymd = [int(x) for x in re.search(r"from_ymd_opt\((\d+), (\d+), (\d+)\)", stmt).groups()]
        hms = [int(x) for x in re.search(r"and_hms_milli_opt\((\d+), (\d+), (\d+), (\d+)\)", stmt).groups()]
        om = re.search(r"(east|west)_opt\(([\d *]+)\)", stmt)
        off = 0
        if om:
            off = 1
            for factor in om.group(2).split("*"):
                off *= int(factor.strip())
            off = off if om.group(1) == "east" else -off
        secs = fixed_secs(ymd[0], ymd[1], ymd[2], hms[0], hms[1], hms[2], off)
        # DateTime<Utc> results carry offset 0 (with_timezone(&Utc)); the
        # relaxed entry reports the offset written, so compare the instant.
        cases.append(("relaxed", s, (0, (secs, hms[3] * 1_000_000, None if m.group(2) == "Utc" else off // 60))))
    body = tests[tests.index("fn test_parse_datetime_utc()"):tests.index("fn test_parse_from_str()")]
    valid = body[body.index("let valid = ["):body.index("];", body.index("let valid = ["))]
    invalid = body[body.index("let invalid = ["):body.index("];", body.index("let invalid = ["))]
    for lit in re.findall(r'"(?:[^"\\]|\\.)*"', valid):
        cases.append(("relaxed", rust_unescape(lit), (0, None)))
    for lit in re.findall(r'"(?:[^"\\]|\\.)*"', re.sub(r"//[^\n]*", "", invalid)):
        cases.append(("relaxed", rust_unescape(lit), (None, None)))
    dtests = open(os.path.join(CHRONO_SRC, "naive", "date", "tests.rs"), encoding="utf-8").read()
    body = dtests[dtests.index("fn test_date_from_str()"):dtests.index("fn test_date_parse_from_str()")]
    valid = body[body.index("let valid = ["):body.index("];", body.index("let valid = ["))]
    invalid = body[body.index("let invalid = ["):body.index("];", body.index("let invalid = ["))]
    for lit in re.findall(r'"(?:[^"\\]|\\.)*"', valid):
        cases.append(("date_relaxed", rust_unescape(lit), (0, None)))
    for lit in re.findall(r'"(?:[^"\\]|\\.)*"', re.sub(r"//[^\n]*", "", invalid)):
        cases.append(("date_relaxed", rust_unescape(lit), (None, None)))
    body = dtests[dtests.index("fn test_date_parse_from_str()"):dtests.index("fn test_day_iterator_limit()")]
    for m in re.finditer(r'NaiveDate::parse_from_str\(("(?:[^"\\]|\\.)*"), "%Y-%m-%d"\)(\.is_err\(\)|,\s*Ok\(ymd\((\d+), (\d+), (\d+)\)\))', body):
        s = rust_unescape(m.group(1))
        if m.group(2) == ".is_err()":
            cases.append(("date", s, (None, None)))
        else:
            cases.append(("date", s, (0, (int(m.group(3)), int(m.group(4)), int(m.group(5))))))
    return cases


ENTRY_INDEX = {"strict": 0, "relaxed": 1, "date": 2, "date_relaxed": 3}


def check_entry_answer(entry, s, want, got_kind, got_value):
    """got_value: a tuple of ints or None. want: (kind or None, value or None)."""
    kind, value = want
    if kind is None:
        return got_kind != 0
    if got_kind != kind:
        return False
    if value is None or kind != 0:
        return True
    if entry == "relaxed" and value[2] is None:  # DateTime<Utc>: the instant only
        return got_value[:2] == value[:2]
    return got_value == value


HARNESS_TEXT = re.compile(r"P (\S+) (\S+) (\S+) (\S+) (\d+)\|[^|]*\| (\d+)\|[^|]*\| (\d+)\|[^|]*\| "
                          r"(\d+)\|[^|]*\| 44")


def parse_harness_text(line):
    """A harness text line -> [(kind, value)] for the four entries."""
    m = HARNESS_TEXT.fullmatch(line)
    if m is None:
        return [(-1, None)] * 4
    out = []
    for i in range(4):
        f = m.group(1 + i)
        v = None if f == "0" else tuple(int(x) for x in f.split(","))
        out.append((int(m.group(5 + i)), v))
    return out


# ---------------------------------------------------------------- durations

def delta_ok(s, n):
    if not 0 <= n < NS:
        return False
    if s > TD_MAX_SECS or s < -TD_MAX_SECS - 1:
        return False
    if s == TD_MAX_SECS and n > 807000000:
        return False
    if s == -TD_MAX_SECS - 1 and n < 193000000:
        return False
    return True


def try_seconds(s):
    return (s, 0) if -TD_MAX_SECS <= s <= TD_MAX_SECS else None


def checked_mul(a, b):
    v = a * b
    return v if I64_MIN <= v <= I64_MAX else None


def td_num_seconds(t):
    s, n = t
    return s + 1 if s < 0 and n > 0 else s


def td_subsec(t):
    s, n = t
    return n - NS if s < 0 and n > 0 else n


def show_delta(t):
    if t is None:
        return "none"
    ns = td_num_seconds(t)
    days = abs(ns) // 86400 * (1 if ns >= 0 else -1)
    secs_part = checked_mul(ns, NS)
    nanos = None if secs_part is None else secs_part + td_subsec(t)
    if nanos is not None and not I64_MIN <= nanos <= I64_MAX:
        nanos = None
    return "%d,%d,%d,%d,%s" % (t[0], t[1], ns, days, "none" if nanos is None else str(nanos))


def td_millis(n):
    if n < -I64_MAX:
        return None
    return n // 1000, n % 1000 * 1000000


def td_neg(t):
    s, n = t
    return (-s, 0) if n == 0 else (-s - 1, NS - n)


def model_add(a, t):
    if not valid_instant(*a):
        return None
    day, sod = divmod(a[0], 86400)
    secs_to_add = td_num_seconds(t)
    frac_to_add = td_subsec(t)
    secs, frac = sod, a[1]
    if frac >= NS:
        if secs_to_add > 0 or (frac_to_add > 0 and frac >= 2 * NS - frac_to_add):
            frac -= NS
        elif secs_to_add < 0:
            frac -= NS
            secs += 1
        else:
            return a[0], frac + frac_to_add
    secs += secs_to_add
    frac += frac_to_add
    if frac < 0:
        frac += NS
        secs -= 1
    elif frac >= NS:
        frac -= NS
        secs += 1
    in_day = secs % 86400
    rest = secs - in_day
    if try_seconds(rest) is None:
        return None
    new_day = day + rest // 86400
    if not DATE_DAY_MIN <= new_day <= DATE_DAY_MAX:
        return None
    return new_day * 86400 + in_day, frac


def model_since(a, b):
    if not (valid_instant(*a) and valid_instant(*b)):
        return None
    da, sa = divmod(a[0], 86400)
    db, sb = divmod(b[0], 86400)
    secs = sa - sb
    frac = a[1] - b[1]
    if sa > sb and b[1] >= NS:
        secs += 1
    elif sa < sb and a[1] >= NS:
        secs -= 1
    secs += frac // NS
    frac %= NS
    return (da - db) * 86400 + secs, frac


def show_instant(r):
    return "none" if r is None else "%d,%d" % r


def from_ts_millis(n):
    s, n2 = n // 1000, n % 1000 * 1000000
    return (s, n2) if valid_instant(s, n2) else None


def model_delta(n, a, b):
    out = ["T", show_delta(try_seconds(n))]
    for mult in (60, 3600, 86400):
        v = checked_mul(n, mult)
        out.append(show_delta(None if v is None else try_seconds(v)))
    out.append(show_delta(td_millis(n)))
    out.append(show_instant(from_ts_millis(n)))
    if delta_ok(*b):
        out.append(show_instant(model_add(a, b)))
        out.append(show_instant(model_add(a, td_neg(b))))
    else:
        out.append("none none")
    out.append(show_delta(model_since(a, b)))
    return " ".join(out)


def python_delta_check(n, a, b, failures):
    """timedelta arithmetic on microsecond-aligned, non-leap values."""
    checked = False
    try:
        ref = dt.timedelta(seconds=n)
        if try_seconds(n) is not None and int(ref.total_seconds()) != n:
            failures.append("PYTHON SECONDS %d" % n)
        checked = True
    except OverflowError:
        pass
    if a[1] % 1000 or b[1] % 1000 or a[1] >= NS or not valid_instant(*a) or not delta_ok(*b):
        return checked
    try:
        x = UTC_EPOCH + dt.timedelta(seconds=a[0], microseconds=a[1] // 1000)
        t = dt.timedelta(seconds=b[0], microseconds=b[1] // 1000)
    except OverflowError:
        return checked
    for sign, want in ((1, model_add(a, b)), (-1, model_add(a, td_neg(b)))):
        try:
            y = x + t if sign == 1 else x - t
        except OverflowError:
            continue
        d = y - UTC_EPOCH
        got = (d.days * 86400 + d.seconds, d.microseconds * 1000)
        if want != got:
            failures.append("PYTHON ADD %s %s %d: %s vs %s" % (a, b, sign, want, got))
        checked = True
    if b[1] < NS and valid_instant(*b):
        try:
            y = UTC_EPOCH + dt.timedelta(seconds=b[0], microseconds=b[1] // 1000)
            d = x - y
            got = (d.days * 86400 + d.seconds, d.microseconds * 1000)
            if model_since(a, b) != got:
                failures.append("PYTHON SINCE %s %s" % (a, b))
            checked = True
        except OverflowError:
            pass
    return checked


# ---------------------------------------------------------------- encoding

def enc_i64(v):
    return bytes([1 if v < 0 else 0]) + abs(v).to_bytes(8, "little")


def enc_u32(v):
    return v.to_bytes(4, "little")


def corpus(rng, quick):
    days = list(range(0, days_from_civil(2201, 1, 1)))  # every day 1970..=2200
    if quick:
        days = days[::37]
    for edge in (DATE_DAY_MIN, DATE_DAY_MAX, CIVIL_DAY_MIN, CIVIL_DAY_MAX, -EPOCH_ORDINAL,
                 -EPOCH_ORDINAL + 1, days_from_civil(0, 1, 1), days_from_civil(10000, 1, 1),
                 days_from_civil(-1, 12, 31), days_from_civil(1000000, 1, 1),
                 days_from_civil(-1000000, 1, 1), days_from_civil(-999999, 1, 1)):
        days += [edge - 1, edge, edge + 1]
    for _ in range(500 if quick else 5000):
        days.append(rng.randrange(-EPOCH_ORDINAL + 1, 2932897 - EPOCH_ORDINAL))
        days.append(rng.randrange(CIVIL_DAY_MIN - 10, CIVIL_DAY_MAX + 10))
        days.append(rng.randrange(DATE_DAY_MIN - 10, DATE_DAY_MAX + 10))

    offsets = [0, -660, 660, 330, -1439, 1439, -1440, 1440, 1, -1, 100001, -100001, 525, -345]
    nanos_pool = [0, 1, 999, 1000, 999999, 1000000, 123000000, 123456000, 123456789, 999999999,
                  NS, NS + 1, NS + 500000000, 2 * NS - 1, 2 * NS, (1 << 32) - 1]
    instants = []
    for s in (SECS_MIN, SECS_MAX, 0, -1, 59, -1, 86399, -86401, 1709190309, 4102444799):
        for ds in (-1, 0, 1):
            for n in nanos_pool:
                for o in (0, -660, 1439, -1439, 1440):
                    instants.append((s + ds, n, o))
    lo, hi = 0, days_from_civil(2201, 1, 1) * 86400
    for _ in range(3000 if quick else 30000):
        s = rng.randrange(lo, hi)
        if rng.random() < 0.1:
            s = s - s % 60 + 59
        n = rng.choice([rng.randrange(0, NS), rng.randrange(0, 1000) * 1000000,
                        rng.randrange(0, 1000000) * 1000, rng.choice(nanos_pool), 0])
        instants.append((s, n, rng.choice(offsets)))
        s2 = rng.randrange(SECS_MIN - 100, SECS_MAX + 100)
        instants.append((s2, rng.choice(nanos_pool), rng.choice(offsets)))
        s3 = rng.randrange(-62135596800, 253402300799)
        instants.append((s3, rng.randrange(0, 1000000) * 1000, rng.choice(offsets)))

    texts = []
    for s, n, o in instants[: (2000 if quick else 20000)]:
        o2 = o if -1439 <= o <= 1439 else 0
        if valid_instant(s, n):
            f = local_fields(s, n, o2)
            for z in (False, True):
                for form in range(5):
                    t = rfc_text(f, o2, form, z)
                    if rng.random() < 0.15:
                        texts.append(t.encode())
            texts.append(rfc_text(f, o2, 4, False).encode())
    malformed = [
        "", "2024", "2024-02-29", "2024-02-29T07:05:09", "2024-02-29T07:05:09Z ",
        " 2024-02-29T07:05:09Z", "2024-02-29T07:05:09+05", "2024-02-29T07:05:09+0530",
        "2024-02-29T07:05:09+05:3", "2024-02-29T07:05:09+05:60", "2024-02-29T07:05:09+05:59",
        "2024-02-29T07:05:09+23:59", "2024-02-29T07:05:09+24:00", "2024-02-29T07:05:09-24:00",
        "2024-02-29T07:05:09\u221211:00", "2024-02-29T07:05:09.Z", "2024-02-29T07:05:09.1234567891234Z",
        "2024-02-29T07:05:60Z", "2016-12-31T23:59:60Z", "2016-12-31T23:59:60.5Z", "2024-02-29T07:05:61Z",
        "2023-02-29T07:05:09Z", "2024-13-01T00:00:00Z", "2024-00-10T00:00:00Z", "2024-01-00T00:00:00Z",
        "2024-02-29T24:00:00Z", "2024-02-29T23:60:00Z", "2024-02-29X07:05:09Z", "2024-02-29_07:05:09Z",
        "0000-01-01T00:00:00Z", "9999-12-31T23:59:59.999999999-23:59", "2024-2-29T7:5:9Z",
        "2024-02-29 07:05:09 UTC", "2024-02-29 07:05:09utc", "2024-02-29 07:05:09 +05 30",
        "2024-02-29T07:05:09 Z", "+2024-02-29T07:05:09Z", "-0001-12-31T23:59:59Z",
        "+262142-12-31T23:59:59Z", "+262143-01-01T00:00:00Z", "-262143-01-01T00:00:00Z",
        "-262144-12-31T23:59:59Z", "-262143-01-01T00:00:00+00:01", "262142-12-31T23:59:59-00:01",
        "2024 - 02 - 29T 07 : 05 : 09Z", "2024-02-29T07:05:09\u3000Z", "2024-02-29T07:05:09\u00a0+05:30",
        "2024-02-29T07:05:09+05\u2003:\u200330", "2024-02-29T07:05:09.+05:30", "2024-02-29t07:05:09z",
        "2024-02-29T07:05:09.000000000000000000001Z", "99999999999999999999-01-01T00:00:00Z",
        "+99999999999999999999-01-01T00:00:00Z", "2024-02-29T07:05:09-00:00", "2024-02-29T07:05:09+00:00junk",
        "2024-02-29T07:05:09+5:30", "2024-02-29T07:05:09+055:30", "2024-02-29\u0085T07:05:09Z",
        "2024-02-29  07:05:09Z", "1970-01-01T00:00:00Z", "1969-12-31T23:59:59.999999999Z",
        "2024-02-29T07:05:09.5\u2212\u2212", "2024-02-29", " 2024-2-9", "2024-02-09 ", "+2024-02-09",
        "-0001-01-01", "2024-2-9", "2024-002-09", "02024-02-09", "2024--02-09", "2024-02-30", "1900-02-29",
        "2000-02-29", "+0002000-02-29", "-262143-01-01", "-262144-12-31", "262142-12-31", "262143-01-01",
        "\u20282024-\u20282-\u20289", "2024-02-9\t", "2024/02/09", "20240209", "2024-02", "-", "+", "+-1-1-1",
        "2147483647-1-1", "+2147483647-01-01", "+2147483648-01-01", "-2147483648-01-01",
        "-2147483649-01-01", "+2147483648-01-01T00:00:00Z", "-9223372036854775808-1-1",
        "+9223372036854775807-1-1", "+9223372036854775808-1-1", "2024-02-09\u2028",
        " 2024 - 2 - 9 ", "2024-2-9 x", "9999999-9-9", "-0000000123456-1-2", "2015-2 -18",
        "2024-02-29T07:05:09 utc  ", "2024-02-29T07:05:09+05:3x", "2024-02-29T07:05:09+05:",
        "2024-02-29T07:05:09+99:59", "2024-02-29T07:05:09+5", "2024-02-29T07:05:09.", ".",
        "2024-02-29T07:05:09\u221205:30", "2024-02-29T07:05:09\u2212", "2024-02-29T07:05:09+\u00e9",
        "2024-02-29T07:05:09+0\u00e9", "2024-02-29T07:05:09+05\u00e9", "2024-02-29T07:05:09+05:\u00e9",
        "2024-02-29T07:05:09+05::::30", "2024-02-29T07:05:09+05 : 30", "2024-02-29T07:05:09+05:70",
        "2024-02-29T07:05:09+05:7", "2024-02-29T07:05:09Zz", "2024-02-29T07:05:09\x1cZ",
        "2024-02-29T07:05:09\u200bZ", "2024-02-29T07:05:09\u180eZ", "2024-02-29T07:05:09\u0085Z",
        "2024-02-29T07:05:09\u1680Z", "2024-02-29T07:05:09\u205fZ", "2024-02-29T07:05:09\u202fZ",
        "2024-02-29T07:05:09\u2029Z", "2024-02-29T07:05:09.5UTC", "2024-02-29T07:05:09.5UT",
        "2024-02-29T07:05:09.5U", "2024-02-29T07:05:09.5utcx", "+262142-12-31T23:59:59+00:00",
        "+262142-12-31T23:59:59-00:00", "-262143-01-01T00:00:00+00:00", "-262143-01-01T00:00:00+23:59",
        "-262143-01-01T23:59:59+23:59", "+262142-12-31T00:00:00-23:59", "+262142-12-31T00:00:00-24:00",
        "+262142-12-31T23:59:60.5-00:01", "2024-02-29T07:05:09+24", "2024-02-29T7:5:9.123456789123+1:2",
        "2024-02-29T07:05:09.0000000000", "2024-02-29T07:05:09.0000000001Z", "12345-01-01T00:00:00Z",
        "2024-02-29T07:05:009Z", "2024-02-29T007:05:09Z", "2024-02-029T07:05:09Z", "2024-002-29",
        "2024-02-29\u00a0", "2024\u3000-02-29", "2024-\u300002-29", "-0-1-1", "+0-1-1", "0-1-1",
        "2024-02-29T07:05:09-\u2212", "\u2212", "2024-1-1T1:1:1Z", "2024-1-1T1:1:1 Z", "2024-1-1T1:1:1  +0100",
    ]
    texts += [m.encode() for m in malformed]
    # Dates for the two date entries: padded and unpadded fields, signed and
    # long years, whitespace before each number and separator and after the day.
    pads = ["", " ", "  ", "\t", "\u3000", "\u00a0", "\u2028", "\u200b", "x"]
    for _ in range(1500 if quick else 15000):
        y = rng.choice([rng.randrange(0, 10000), rng.randrange(YEAR_MIN - 3, YEAR_MAX + 4),
                        rng.randrange(-(1 << 31) - 3, (1 << 31) + 3), rng.choice([0, 1, 9999, 10000])])
        mo, d = rng.randrange(0, 14), rng.choice([rng.randrange(0, 33), 28, 29, 30, 31])
        if rng.random() < 0.6:
            mo, d = rng.randrange(1, 13), rng.randrange(1, 29)
        if y < 0:
            ys = "-" + rng.choice(["%d", "%04d", "%07d"]) % -y
        else:
            ys = rng.choice(["%d", "%04d", "+%d", "+%04d", "%05d"]) % y
        ms = rng.choice(["%d", "%02d", "%03d"]) % mo
        ds = rng.choice(["%d", "%02d", "%03d"]) % d
        parts = [rng.choice(pads) if rng.random() < 0.3 else "" for _ in range(6)]
        t = (parts[0] + ys + parts[1] + "-" + parts[2] + ms + parts[3] + "-" + parts[4] + ds
             + parts[5]).encode()
        if len(t) <= 255:
            texts.append(t)
    base = [m.encode() for m in malformed] + texts[:2000]
    for _ in range(4000 if quick else 40000):
        t = bytearray(rng.choice(base))
        kind = rng.randrange(8)
        if kind == 0 and t:
            del t[rng.randrange(len(t)):]
        elif kind == 1 and t:
            t[rng.randrange(len(t))] = rng.choice(b"0123456789-:T tzZ+.")
        elif kind == 2:
            t.insert(rng.randrange(len(t) + 1), rng.choice(b" 0:-.+Z"))
        elif kind == 3 and t:
            del t[rng.randrange(len(t))]
        elif kind == 4:
            i = rng.randrange(len(t) + 1)
            t[i:i] = rng.choice(["\u2212", "\u3000", "\u00a0", "\u2009", "UTC", "utc", "\u00e9", "\u0085",
                                  "\u1680", "\u2028", "\u2029", "\u202f", "\u205f", "\u180e", "\u200b",
                                  "\x1c", "\x0b", "\u2003"]).encode()
        elif kind == 5 and t:
            t[rng.randrange(len(t))] = rng.randrange(32, 127)
        elif kind == 6:
            t += rng.choice([b"0", b"00", b"000000000000", b" ", b"Z"])
        else:
            t = bytearray(rng.choice(b"0123456789-:T .Z+") for _ in range(rng.randrange(0, 40)))
        try:
            bytes(t).decode()
        except UnicodeDecodeError:
            continue
        if len(t) <= 255:
            texts.append(bytes(t))

    ns_edges = [0, 1, -1, TD_MAX_SECS, TD_MAX_SECS + 1, -TD_MAX_SECS, -TD_MAX_SECS - 1,
                153722867280912, 153722867280913, -153722867280912, -153722867280913,
                2562047788015, 2562047788016, -2562047788015, -2562047788016,
                106751991167, 106751991168, -106751991167, -106751991168,
                I64_MAX, I64_MIN, I64_MIN + 1, SECS_MAX * 1000 + 999, SECS_MAX * 1000 + 1000,
                SECS_MIN * 1000, SECS_MIN * 1000 - 1]
    deltas = []
    a_pool = [(SECS_MIN, 0), (SECS_MAX, 0), (SECS_MAX, 999999999), (SECS_MIN, 1), (59, NS), (59, NS + 1),
              (86399, NS), (86399, 2 * NS - 1), (-1, NS), (0, 0), (58, NS)]
    b_pool = [(0, 0), (0, 1), (-1, 999999999), (1, 0), (-1, 0), (0, 500000000), (-1, 500000000),
              (TD_MAX_SECS, 807000000), (TD_MAX_SECS, 807000001), (-TD_MAX_SECS - 1, 193000000),
              (-TD_MAX_SECS - 1, 192999999), (86400, 0), (-86400, 0), (SECS_MAX - SECS_MIN, 0),
              (SECS_MIN - SECS_MAX, 0), (0, NS), (59, NS), (60, 0)]
    for n in ns_edges:
        for a in a_pool:
            for b in b_pool:
                if rng.random() < 0.3:
                    deltas.append((n, a, b))
    for _ in range(3000 if quick else 30000):
        n = rng.choice([rng.randrange(-10 ** 6, 10 ** 6), rng.randrange(I64_MIN, I64_MAX),
                        rng.choice(ns_edges) + rng.randrange(-2, 3)])
        n = max(I64_MIN, min(I64_MAX, n))
        s = rng.randrange(-62135596800, 253402300799)
        an = rng.choice([rng.randrange(0, 1000000) * 1000, rng.randrange(0, NS), NS + rng.randrange(0, NS)])
        if an >= NS:
            s = s - s % 60 + 59
        a = rng.choice([(s, an), rng.choice(a_pool)])
        bs = rng.choice([rng.randrange(-10 ** 6, 10 ** 6), rng.randrange(-10 ** 11, 10 ** 11),
                         rng.randrange(-TD_MAX_SECS - 2, TD_MAX_SECS + 2), rng.randrange(-62135596800, 253402300799)])
        bn = rng.choice([rng.randrange(0, 1000000) * 1000, rng.randrange(0, NS), NS + rng.randrange(0, NS)])
        if bn >= NS and rng.random() < 0.8:
            bs = bs - bs % 60 + 59
        deltas.append((n, a, rng.choice([(bs, bn), rng.choice(b_pool)])))
    return days, instants, texts, deltas


def run(binary, days, instants, texts, deltas):
    payload = bytearray()
    for d in days:
        payload += bytes([0, 9]) + enc_i64(d)
    for s, n, o in instants:
        payload += bytes([1, 22]) + enc_i64(s) + enc_u32(n) + enc_i64(o)
    for t in texts:
        payload += bytes([2, len(t)]) + t
    for n, a, b in deltas:
        payload += bytes([3, 35]) + enc_i64(n) + enc_i64(a[0]) + enc_u32(a[1]) + enc_i64(b[0]) + enc_u32(b[1])
    out = subprocess.run([binary], input=bytes(payload), capture_output=True, check=False)
    lines = out.stdout.decode("utf-8", errors="replace").split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    total = len(days) + len(instants) + len(texts) + len(deltas)
    if out.returncode != 0 or len(lines) != total:
        sys.exit("harness failed: exit %d, %d lines for %d records\n%s" % (
            out.returncode, len(lines), total, out.stderr.decode(errors="replace")[:2000]))
    return lines


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--binary", default=DEFAULT_BINARY)
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    days, instants, texts, deltas = corpus(rng, args.quick)
    answers = entry_known_answers()
    texts += [s for _, s, _ in answers]
    lines = run(args.binary, days, instants, texts, deltas)
    mismatches = []
    failures = []
    diffs = {"leap-second": 0, "year-0": 0, "z-or-minus-sign": 0, "python-accepts-non-rfc3339": 0}
    py = {"days": 0, "instants": 0, "deltas": 0}
    it = iter(lines)
    for d in days:
        line, want = next(it), model_day(d)
        if line != want:
            mismatches.append("DAY %d\n  got  %s\n  want %s" % (d, line, want))
        if python_day_check(d, failures):
            py["days"] += 1
    for s, n, o in instants:
        line, want = next(it), model_instant(s, n, o)
        if line != want:
            mismatches.append("INSTANT %d %d %d\n  got  %s\n  want %s" % (s, n, o, line, want))
        if python_instant_check(s, n, o, failures):
            py["instants"] += 1
    accepted = {"strict": 0, "relaxed": 0, "date": 0, "date_relaxed": 0}
    kinds = {e: {} for e in ENTRY_INDEX}
    text_lines = {}
    for t in texts:
        line, want = next(it), model_text(t)
        text_lines[t] = line
        if line != want:
            mismatches.append("TEXT %r\n  got  %s\n  want %s" % (t, line, want))
        outs = chrono_outcomes(t)
        for e, i in ENTRY_INDEX.items():
            accepted[e] += outs[i][0] == 0
            kinds[e][outs[i][0]] = kinds[e].get(outs[i][0], 0) + 1
        st, rl = model_strict(t), model_relaxed(t)
        if st is not None and rl != st:
            failures.append("STRICT ACCEPTS, RELAXED DIFFERS %r" % t)
        models_agree(t, failures)
        python_strict_check(t, diffs, failures)
    for entry, s, want in answers:
        idx = ENTRY_INDEX[entry]
        harness = parse_harness_text(text_lines[s])[idx]
        model = chrono_outcomes(s)[idx]
        for who, (k, v) in (("harness", harness), ("transcription", model)):
            if not check_entry_answer(entry, s, want, k, v):
                failures.append("KNOWN ANSWER (%s) %s %r: %s %s, chrono test %s" % (
                    entry, who, s, who, (k, v), want))
    item_used, item_skipped, item_failures = item_known_answers()
    failures += item_failures
    for n, a, b in deltas:
        line, want = next(it), model_delta(n, a, b)
        if line != want:
            mismatches.append("DELTA %d %s %s\n  got  %s\n  want %s" % (n, a, b, line, want))
        if python_delta_check(n, a, b, failures):
            py["deltas"] += 1
    for m in mismatches[:15]:
        print(m)
    for f in failures[:15]:
        print(f)
    print("records: %d days, %d instants, %d texts, %d duration records" % (
        len(days), len(instants), len(texts), len(deltas)))
    print("texts accepted: strict %d, relaxed %d, %%Y-%%m-%%d %d, NaiveDate::from_str %d" % (
        accepted["strict"], accepted["relaxed"], accepted["date"], accepted["date_relaxed"]))
    print("error kinds seen (kind: texts): %s" % {e: dict(sorted(k.items())) for e, k in kinds.items()})
    print("chrono known answers: %d entry-level (harness and transcription), "
          "%d item-level (transcription), %d item-level skipped (items the entries do not use)" % (
              len(answers), item_used, item_skipped))
    print("checked against Python: %s" % py)
    print("deliberate differences from Python: %s" % diffs)
    print("harness/model mismatches: %d, model/Python failures: %d" % (len(mismatches), len(failures)))
    sys.exit(1 if mismatches or failures else 0)


if __name__ == "__main__":
    main()
