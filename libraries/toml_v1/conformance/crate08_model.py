"""Transcription of the Rust crate `toml` 0.8.23 (toml_edit 0.22.27, winnow
0.7.15), read from the crate sources, combinator by combinator.

This is the oracle of the harness for the first parse. It is NOT the crate:
it was written from the crate's sources, never run against the crate. It keeps
the crate's own structure (winnow's combinators, then toml_edit's parsers in
the same order with the same contexts) so that error positions and message
texts come out of winnow's rules and not of a second hand derivation; the
Makoto package is a direct recursive-descent reader derived separately.

`load(text)` returns `("ok", tree)` or `("err", offset, display_text)`.
Tree: ("table", {key: node}), ("array", [node]), ("string", str),
("integer", int), ("float", float), ("boolean", bool), ("datetime", str).
"""

import math
import struct

LIMIT = 80
PRIVATE_KEY = "$__toml_private_datetime"


# ---------------------------------------------------------------- winnow

class Fail(Exception):
    """winnow::error::ErrMode<ContextError>: backtrack unless `cut`."""

    def __init__(self, cause=None):
        super().__init__()
        self.cut = False
        self.context = []
        self.cause = cause


class Cause(Exception):
    """An external error given to `try_map`."""


class Input:
    def __init__(self, data):
        self.data = data
        self.pos = 0
        self.end = len(data)
        self.depth = 0

    def sub(self, start, end):
        other = Input(self.data)
        other.pos, other.end = start, end
        return other


def in_set(byte, spec):
    for item in spec:
        if isinstance(item, tuple):
            if item[0] <= byte <= item[1]:
                return True
        elif byte == item:
            return True
    return False


def any_(i):
    if i.pos >= i.end:
        raise Fail()
    i.pos += 1
    return i.data[i.pos - 1]


def verify(p, test):
    def run(i):
        start = i.pos
        out = p(i)
        if not test(out):
            i.pos = start
            raise Fail()
        return out
    return run


def one_of(*spec):
    return verify(any_, lambda b: in_set(b, spec))


def none_of(*spec):
    return verify(any_, lambda b: not in_set(b, spec))


def literal(text):
    def run(i):
        if i.data[i.pos:min(i.end, i.pos + len(text))] != text:
            raise Fail()
        i.pos += len(text)
        return text
    return run


def take_while(low, high, *spec):
    def run(i):
        k = i.pos
        while k < i.end and (high is None or k - i.pos < high) and in_set(i.data[k], spec):
            k += 1
        if k - i.pos < low:
            raise Fail()
        out = i.data[i.pos:k]
        i.pos = k
        return out
    return run


def take(n):
    def run(i):
        if i.end - i.pos < n:
            raise Fail()
        i.pos += n
        return i.data[i.pos - n:i.pos]
    return run


def rest(i):
    out = i.data[i.pos:i.end]
    i.pos = i.end
    return out


def eof(i):
    if i.pos != i.end:
        raise Fail()
    return b""


def empty(i):
    return None


def fail(i):
    raise Fail()


def seq(*ps):
    def run(i):
        return tuple(p(i) for p in ps)
    return run


def alt(*ps):
    def run(i):
        start = i.pos
        last = None
        for p in ps:
            i.pos = start
            try:
                return p(i)
            except Fail as e:
                if e.cut:
                    raise
                last = e
        raise last
    return run


def opt(p):
    def run(i):
        start = i.pos
        try:
            return (p(i),)
        except Fail as e:
            if e.cut:
                raise
            i.pos = start
            return None
    return run


def peek(p):
    def run(i):
        start = i.pos
        try:
            return p(i)
        finally:
            i.pos = start
    return run


def cut_err(p):
    def run(i):
        try:
            return p(i)
        except Fail as e:
            e.cut = True
            raise
    return run


def context(p, *items):
    """`.context(a).context(b)`: added inner to outer, in the order written."""
    def run(i):
        try:
            return p(i)
        except Fail as e:
            e.context.extend(items)
            raise
    return run


def mapped(p, f):
    def run(i):
        return f(p(i))
    return run


def try_map(p, f):
    def run(i):
        start = i.pos
        out = p(i)
        try:
            return f(out)
        except Cause as cause:
            i.pos = start
            raise Fail(str(cause)) from None
    return run


def and_then(outer, inner):
    def run(i):
        start = i.pos
        out = outer(i)
        end = i.pos
        o = i.sub(end - len(out), end)
        try:
            return inner(o)
        except Fail:
            i.pos = start
            raise
    return run


def taken(p):
    def run(i):
        start = i.pos
        p(i)
        return i.data[start:i.pos]
    return run


def spanned(p):
    def run(i):
        start = i.pos
        out = p(i)
        return out, (start, i.pos)
    return run


def repeat(low, p):
    def run(i):
        out = []
        if low == 1:
            out.append(p(i))
        while True:
            start = i.pos
            try:
                item = p(i)
            except Fail as e:
                if e.cut:
                    raise
                i.pos = start
                return out
            assert i.pos != start, "`repeat` parsers must always consume"
            out.append(item)
    return run


def separated(low, p, sep):
    def run(i):
        out = []
        start = i.pos
        try:
            out.append(p(i))
        except Fail as e:
            if e.cut or low == 1:
                raise
            i.pos = start
            return out
        while True:
            start = i.pos
            try:
                sep(i)
                item = p(i)
            except Fail as e:
                if e.cut:
                    raise
                i.pos = start
                return out
            out.append(item)
    return run


def dispatch(scrutinee, choose):
    def run(i):
        return choose(scrutinee(i))(i)
    return run


# StrContext
def label(text):
    return ("label", text)


def char(c):
    if c == "\n":
        return ("expected", "newline")
    return ("expected", "`" + c + "`")


def string_lit(s):
    return ("expected", "`" + s + "`")


def description(s):
    return ("expected", s)


def message(e):
    labels = [t for k, t in e.context if k == "label"]
    expected = [t for k, t in e.context if k == "expected"]
    out = []
    if labels:
        out.append("invalid " + labels[0])
    if expected:
        out.append("expected " + ", ".join(expected))
    if e.cause is not None:
        out.append(e.cause)
    return "\n".join(out)


# --------------------------------------------------------------- errors

OUT_OF_RANGE = "value is out of range"
RECURSION = "recursion limit exceeded"


def key_metrics(raw):
    unquoted = len(raw) > 0
    single = double = codes = escape = False
    for b in raw:
        if not (97 <= b <= 122 or 65 <= b <= 90 or 48 <= b <= 57 or b in (45, 95)):
            unquoted = False
        if b == 39:
            single = True
        elif b == 34:
            double = True
        elif b == 92:
            escape = True
        elif b == 9:
            pass
        elif b <= 31 or b == 127:
            codes = True
    return unquoted, single, double, codes, escape


def default_repr(key):
    """toml_write 0.1.2 TomlKeyBuilder::as_default"""
    unquoted, single, double, codes, escape = key_metrics(key.encode())
    if unquoted:
        return key
    if not (codes or escape or double):
        return '"' + basic_body(key) + '"'
    if not (codes or single):
        return "'" + key + "'"
    return '"' + basic_body(key) + '"'


def basic_body(key):
    named = {8: "\\b", 9: "\\t", 10: "\\n", 12: "\\f", 13: "\\r", 34: '\\"', 92: "\\\\"}
    out = []
    for c in key:
        o = ord(c)
        if o in named:
            out.append(named[o])
        elif o <= 31 or o == 127:
            out.append("\\u%04X" % o)
        else:
            out.append(c)
    return "".join(out)


def duplicate_here(key):
    return Cause("duplicate key `%s`" % key)


def duplicate_in(key, path):
    if not path:
        return Cause("duplicate key `%s` in document root" % key)
    return Cause("duplicate key `%s` in table `%s`" % (key, ".".join(path)))


def extend_wrong_type(path, i, actual):
    return Cause("dotted key `%s` attempted to extend non-table type (%s)"
                 % (".".join(path[:i + 1]), actual))


# --------------------------------------------------------------- trivia

WSCHAR = (32, 9)
NON_ASCII = (0x80, 0xFF)
NON_EOL = (0x09, (0x20, 0x7E), NON_ASCII)

ws = take_while(0, None, *WSCHAR)
comment = seq(literal(b"#"), take_while(0, None, *NON_EOL))
newline = dispatch(any_, lambda b: empty if b == 10 else (one_of(10) if b == 13 else fail))
ws_newline = repeat(0, alt(newline, take_while(1, None, *WSCHAR)))
ws_newlines = seq(newline, ws_newline)


def ws_comment_newline(i):
    start = i.pos
    while True:
        ws(i)
        token = opt(peek(any_))(i)
        if token == (35,):
            seq(comment, newline)(i)
        elif token in ((10,), (13,)):
            newline(i)
        else:
            break
        if i.pos == start:
            break
        start = i.pos


line_ending = alt(newline, eof)


def line_trailing(i):
    seq(ws, opt(comment))(i)
    line_ending(i)


# --------------------------------------------------------------- numbers

DIGIT = (48, 57)
HEXDIG = (DIGIT, (65, 70), (97, 102))
digit = one_of(DIGIT)
EXPECT_DIGIT = description("digit")


def grouped(first, item):
    return seq(first, repeat(0, alt(item, seq(one_of(95), context(cut_err(item), EXPECT_DIGIT)))))


dec_int = context(
    taken(seq(opt(one_of(43, 45)), alt(grouped(one_of((49, 57)), digit), digit))),
    label("integer"))


def radix_int(prefix, spec, name):
    d = one_of(*spec)
    return context(
        mapped(seq(literal(prefix), taken(cut_err(grouped(d, d)))), lambda t: t[1]),
        label(name))


hex_int = radix_int(b"0x", HEXDIG, "hexadecimal integer")
oct_int = radix_int(b"0o", ((48, 55),), "octal integer")
bin_int = radix_int(b"0b", ((48, 49),), "binary integer")


def to_i64(radix):
    def run(raw):
        value = int(raw.replace(b"_", b""), radix)
        if value > 2**63 - 1:
            raise Cause("number too large to fit in target type")
        if value < -2**63:
            raise Cause("number too small to fit in target type")
        return value
    return run


def choose_integer(head):
    if head == (b"0x",):
        return cut_err(try_map(hex_int, to_i64(16)))
    if head == (b"0o",):
        return cut_err(try_map(oct_int, to_i64(8)))
    if head == (b"0b",):
        return cut_err(try_map(bin_int, to_i64(2)))
    return and_then(dec_int, cut_err(try_map(rest, to_i64(10))))


integer = dispatch(peek(opt(take(2))), choose_integer)

def rust_float(raw):
    """`f64::from_str`: Python's rounding, with the exponent read as
    core::num::dec2flt::parse::parse_scientific does (no growth from 65536)."""
    text = raw.replace(b"_", b"").lower()
    mantissa, _, exponent = text.partition(b"e")
    sign = exponent[:1] if exponent[:1] in (b"+", b"-") else b""
    value = 0
    for b in exponent[len(sign):]:
        if value < 0x10000:
            value = 10 * value + b - 48
    return float(mantissa + b"e" + sign + str(value).encode())


zero_prefixable_int = taken(grouped(digit, digit))
frac = seq(literal(b"."), context(cut_err(zero_prefixable_int), EXPECT_DIGIT))
exp = seq(one_of(101, 69), opt(one_of(43, 45)), cut_err(zero_prefixable_int))
float_ = taken(seq(dec_int, alt(exp, seq(frac, opt(exp)))))
inf = mapped(literal(b"inf"), lambda _: math.inf)
nan = mapped(literal(b"nan"), lambda _: math.nan)


def signed_special(t):
    sign, value = t
    if sign == (45,):
        return math.copysign(value, -1.0) if math.isnan(value) else -value
    return value


special_float = mapped(seq(opt(one_of(43, 45)), alt(inf, nan)), signed_special)
float_value = context(
    alt(and_then(float_, cut_err(verify(
            mapped(rest, rust_float), lambda f: f != math.inf))),
        special_float),
    label("floating-point number"))

true_ = seq(peek(literal(b"t")), cut_err(literal(b"true")))
false_ = seq(peek(literal(b"f")), cut_err(literal(b"false")))


# ------------------------------------------------------------- date-time

def unsigned_digits(low, high):
    return take_while(low, high, DIGIT)


def ranged(low, high):
    def check(raw):
        value = int(raw)
        if not low <= value <= high:
            raise Cause(OUT_OF_RANGE)
        return value
    return try_map(unsigned_digits(2, 2), check)


date_month = ranged(1, 12)
date_mday = ranged(1, 31)
time_hour = ranged(0, 23)
time_minute = ranged(0, 59)
time_second = ranged(0, 60)
time_secfrac = mapped(seq(literal(b"."), unsigned_digits(1, None)),
                      lambda t: int((t[1][:9] + b"000000000")[:9]))


def full_date(i):
    year = int(unsigned_digits(4, 4)(i))
    literal(b"-")(i)
    month = cut_err(date_month)(i)
    cut_err(literal(b"-"))(i)
    day_start = i.pos
    day = cut_err(date_mday)(i)
    leap = year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)
    if month == 2:
        most = 29 if leap else 28
    elif month in (4, 6, 9, 11):
        most = 30
    else:
        most = 31
    if most < day:
        i.pos = day_start
        e = Fail(OUT_OF_RANGE)
        e.cut = True
        raise e
    return year, month, day


partial_time = mapped(
    seq(time_hour, literal(b":"),
        cut_err(seq(time_minute, literal(b":"), time_second, opt(time_secfrac)))),
    lambda t: (t[0], t[2][0], t[2][2], t[2][3][0] if t[2][3] else 0))

time_offset = context(
    alt(mapped(one_of(90, 122), lambda _: "Z"),
        mapped(seq(one_of(43, 45), cut_err(seq(time_hour, literal(b":"), time_minute))),
               lambda t: (-1 if t[0] == 45 else 1) * (t[1][0] * 60 + t[1][2]))),
    label("time offset"))


def show_date(d):
    return "%04d-%02d-%02d" % d


def show_time(t):
    text = "%02d:%02d:%02d" % t[:3]
    if t[3]:
        text += "." + ("%09d" % t[3]).rstrip("0")
    return text


def show_offset(o):
    if o == "Z":
        return "Z"
    sign = "+"
    if o < 0:
        sign, o = "-", -o
    return "%s%02d:%02d" % (sign, o // 60, o % 60)


def show_full(t):
    date, more = t
    if more is None:
        return show_date(date)
    _, time, offset = more[0]
    text = show_date(date) + "T" + show_time(time)
    if offset is not None:
        text += show_offset(offset[0])
    return text


date_time = alt(
    context(mapped(seq(full_date, opt(seq(one_of(84, 116, 32), partial_time, opt(time_offset)))),
                   show_full),
            label("date-time")),
    context(mapped(partial_time, show_time), label("time")))


# --------------------------------------------------------------- strings

BASIC_UNESCAPED = WSCHAR + (0x21, (0x23, 0x5B), (0x5D, 0x7E), NON_ASCII)
LITERAL_CHAR = (0x09, (0x20, 0x26), (0x28, 0x7E), NON_ASCII)


def hexescape(n):
    p = verify(take_while(0, n, *HEXDIG), lambda b: len(b) == n)

    def to_char(raw):
        value = int(raw, 16)
        if value > 0x10FFFF or 0xD800 <= value <= 0xDFFF:
            raise Cause(OUT_OF_RANGE)
        return chr(value).encode()
    return try_map(p, to_char)


SIMPLE_ESCAPES = {98: b"\x08", 102: b"\x0c", 110: b"\n", 114: b"\r", 116: b"\t", 92: b"\\", 34: b'"'}


def choose_escape(b):
    if b in SIMPLE_ESCAPES:
        return lambda i: SIMPLE_ESCAPES[b]
    if b == 117:
        return context(cut_err(hexescape(4)), label("unicode 4-digit hex code"))
    if b == 85:
        return context(cut_err(hexescape(8)), label("unicode 8-digit hex code"))
    return context(cut_err(fail), label("escape sequence"), *[char(c) for c in 'bfnrtuU\\"'])


escaped = mapped(seq(literal(b"\\"), dispatch(any_, choose_escape)), lambda t: t[1])
basic_chars = alt(take_while(1, None, *BASIC_UNESCAPED), escaped)


def basic_string(i):
    one_of(34)(i)
    out = b"".join(repeat(0, basic_chars)(i))
    context(cut_err(one_of(34)), label("basic string"))(i)
    return out


mlb_escaped_nl = mapped(repeat(1, seq(literal(b"\\"), ws, ws_newlines)), lambda _: b"")
mlb_content = alt(take_while(1, None, *BASIC_UNESCAPED), mlb_escaped_nl, escaped,
                  mapped(newline, lambda _: b"\n"))


def quotes(q, term):
    def run(i):
        start = i.pos
        try:
            out = literal(q * 2)(i)
            peek(term)(i)
            return out
        except Fail as e:
            if e.cut:
                raise
            i.pos = start
            out = literal(q)(i)
            peek(term)(i)
            return out
    return run


def ml_basic_body(i):
    out = []
    while True:
        c = opt(mlb_content)(i)
        if c is None:
            break
        out.append(c[0])
    while True:
        q = opt(quotes(b'"', none_of(34)))(i)
        if q is None:
            break
        c = opt(mlb_content)(i)
        if c is None:
            break
        out.append(q[0])
        out.append(c[0])
        while True:
            c = opt(mlb_content)(i)
            if c is None:
                break
            out.append(c[0])
    q = opt(quotes(b'"', literal(b'"""')))(i)
    if q is not None:
        out.append(q[0])
    return b"".join(out)


ML_BASIC = label("multiline basic string")
ml_basic_string = mapped(
    seq(literal(b'"""'),
        context(seq(opt(newline), cut_err(ml_basic_body)), ML_BASIC),
        context(cut_err(literal(b'"""')), ML_BASIC)),
    lambda t: t[1][1])

literal_string = context(
    mapped(seq(literal(b"'"), cut_err(take_while(0, None, *LITERAL_CHAR)), cut_err(literal(b"'"))),
           lambda t: t[1]),
    label("literal string"))

mll_content = alt(one_of(*LITERAL_CHAR), newline)
ml_literal_body = taken(seq(
    repeat(0, mll_content),
    repeat(0, seq(quotes(b"'", none_of(39)), repeat(1, mll_content))),
    opt(quotes(b"'", literal(b"'''")))))
ML_LITERAL = label("multiline literal string")
ml_literal_string = mapped(
    seq(seq(literal(b"'''"), opt(newline)),
        context(cut_err(ml_literal_body), ML_LITERAL),
        context(cut_err(literal(b"'''")), ML_LITERAL)),
    lambda t: t[1].replace(b"\r\n", b"\n"))

string = alt(ml_basic_string, basic_string, ml_literal_string, literal_string)


# ------------------------------------------------------------------ keys

BARE = ((65, 90), (97, 122), DIGIT, 45, 95)


def choose_key(b):
    if b == 34:
        return basic_string
    if b == 39:
        return literal_string
    return take_while(1, None, *BARE)


simple_key = dispatch(peek(any_), choose_key)


def check_depth(keys):
    if len(keys) >= LIMIT:
        raise Cause(RECURSION)
    return keys


key = try_map(
    context(separated(1, mapped(seq(ws, simple_key, ws), lambda t: t[1].decode()), literal(b".")),
            label("key")),
    check_depth)


# ---------------------------------------------------------------- values

class Table:
    """toml_edit::Table and InlineTable: ordered items and two marks."""
    kind = "table"

    def __init__(self, implicit=False, dotted=False):
        self.items = {}
        self.implicit = implicit
        self.dotted = dotted


class InlineTable(Table):
    kind = "inline table"


class TableArray:
    kind = "array of tables"

    def __init__(self):
        self.tables = []


class Value:
    def __init__(self, kind, value):
        self.kind = kind
        self.value = value


def check_recursion(p):
    def run(i):
        i.depth += 1
        if LIMIT <= i.depth:
            e = Fail(RECURSION)
            e.cut = True
            raise e
        out = p(i)
        i.depth -= 1
        return out
    return run


def array_value(i):
    ws_comment_newline(i)
    v = value(i)
    ws_comment_newline(i)
    return v


def array_values(i):
    if peek(opt(literal(b"]")))(i) is not None:
        return []
    items = separated(0, array_value, literal(b","))(i)
    if items:
        opt(literal(b","))(i)
    ws_comment_newline(i)
    return items


array = mapped(
    seq(literal(b"["), cut_err(array_values),
        context(cut_err(literal(b"]")), label("array"), char("]"))),
    lambda t: Value("array", t[1]))


def inline_descend(table, path):
    for i, k in enumerate(path):
        child = table.items.get(k)
        if child is None:
            child = InlineTable(implicit=True, dotted=True)
            table.items[k] = child
        elif isinstance(child, InlineTable):
            if not child.implicit:
                raise duplicate_here(k)
        else:
            raise extend_wrong_type(path, i, child.kind)
        table = child
    return table


def table_from_pairs(t):
    root = InlineTable()
    for path, v in t[0]:
        path, k = path[:-1], path[-1]
        table = inline_descend(root, path)
        if table.dotted == (not path):
            raise duplicate_here(k)
        if k in table.items:
            raise duplicate_here(k)
        table.items[k] = v
    return root


EXPECT_ASSIGN = (char("."), char("="))
inline_keyval = mapped(
    seq(lambda i: key(i),
        cut_err(seq(context(one_of(61), *EXPECT_ASSIGN), seq(ws, lambda i: value(i), ws)))),
    lambda t: (t[0], t[1][1][1]))
inline_table = mapped(
    seq(literal(b"{"),
        cut_err(try_map(seq(separated(0, inline_keyval, literal(b",")), ws), table_from_pairs)),
        context(cut_err(literal(b"}")), label("inline table"), char("}"))),
    lambda t: t[1])

STRING_HINT = (label("string"), char('"'), char("'"))


def kinded(kind, p):
    return mapped(p, lambda v: Value(kind, v))


number = alt(kinded("datetime", date_time), kinded("float", float_value), kinded("integer", integer))


def choose_value(b):
    if b in (34, 39):
        return kinded("string", mapped(string, lambda raw: raw.decode()))
    if b == 91:
        return check_recursion(array)
    if b == 123:
        return check_recursion(inline_table)
    if b in (43, 45) or 48 <= b <= 57:
        return number
    if b == 95:
        return context(kinded("integer", integer), description("leading digit"))
    if b == 46:
        return context(kinded("float", float_value), description("leading digit"))
    if b == 116:
        return context(kinded("boolean", mapped(true_, lambda _: True)), *STRING_HINT)
    if b == 102:
        return context(kinded("boolean", mapped(false_, lambda _: False)), *STRING_HINT)
    if b == 105:
        return context(kinded("float", inf), *STRING_HINT)
    if b == 110:
        return context(kinded("float", nan), *STRING_HINT)
    return context(fail, *STRING_HINT)


value = dispatch(peek(any_), choose_value)


# -------------------------------------------------------------- document

class State:
    """toml_edit parser/state.rs ParseState"""

    def __init__(self):
        self.root = Table()
        self.current = Table()
        self.is_array = False
        self.path = []

    def descend(self, table, path, dotted):
        for i, k in enumerate(path):
            child = table.items.get(k)
            if child is None:
                child = Table(implicit=True, dotted=dotted)
                table.items[k] = child
            elif isinstance(child, TableArray):
                child = child.tables[-1]
            elif isinstance(child, InlineTable) or isinstance(child, Value):
                raise extend_wrong_type(path, i, child.kind)
            elif dotted and not child.implicit:
                raise duplicate_here(k)
            table = child
        return table

    def on_keyval(self, t):
        full, v = t
        path, k = full[:-1], full[-1]
        table = self.descend(self.current, path, True)
        if table.dotted == (not path):
            raise duplicate_here(k)
        if k in table.items:
            raise duplicate_in(k, self.path)
        table.items[k] = v

    def finalize(self):
        table, path = self.current, self.path
        self.current, self.path = Table(), []
        if not path:
            assert not self.root.items
            self.root = table
        elif self.is_array:
            parent = self.descend(self.root, path[:-1], False)
            entry = parent.items.setdefault(path[-1], TableArray())
            if not isinstance(entry, TableArray):
                raise duplicate_in(default_repr(path[-1]), path[:-1])
            entry.tables.append(table)
        else:
            parent = self.descend(self.root, path[:-1], False)
            entry = parent.items.get(path[-1])
            if entry is not None and not (type(entry) is Table and entry.implicit):
                raise duplicate_in(default_repr(path[-1]), path[:-1])
            parent.items[path[-1]] = table

    def on_std_header(self, path):
        self.finalize()
        parent = self.descend(self.root, path[:-1], False)
        entry = parent.items.pop(path[-1], None)
        if entry is not None:
            if type(entry) is Table and entry.implicit and not entry.dotted:
                self.current = entry
            else:
                raise duplicate_in(default_repr(path[-1]), path[:-1])
        self.current.implicit = False
        self.current.dotted = False
        self.is_array = False
        self.path = path

    def on_array_header(self, path):
        self.finalize()
        parent = self.descend(self.root, path[:-1], False)
        entry = parent.items.setdefault(path[-1], TableArray())
        if not isinstance(entry, TableArray):
            raise duplicate_in(default_repr(path[-1]), path[:-1])
        self.current.implicit = False
        self.current.dotted = False
        self.is_array = True
        self.path = path


def document(state):
    keyval = try_map(
        mapped(seq(key, cut_err(seq(
            context(one_of(61), *EXPECT_ASSIGN),
            seq(ws, value, context(line_trailing, char("\n"), char("#")))))),
            lambda t: (t[0], t[1][1][1])),
        state.on_keyval)

    def header(open_, close, on_header):
        return try_map(
            mapped(seq(literal(open_), cut_err(key),
                       context(cut_err(literal(close)), char("."), string_lit(close.decode())),
                       context(cut_err(line_trailing), char("\n"), char("#"))),
                   lambda t: t[1]),
            on_header)

    std_table = header(b"[", b"]", state.on_std_header)
    array_table = header(b"[[", b"]]", state.on_array_header)
    table = context(
        dispatch(peek(take(2)), lambda head: array_table if head == b"[[" else std_table),
        label("table header"))

    def choose(b):
        if b == 35:
            return cut_err(seq(comment, line_ending))
        if b == 91:
            return cut_err(table)
        if b in (10, 13):
            return newline
        return cut_err(keyval)

    return seq(opt(literal(b"\xef\xbb\xbf")), ws,
               repeat(0, seq(dispatch(peek(any_), choose), ws)), eof)


# --------------------------------------------------------------- display

def translate_position(data, index):
    if not data:
        return 0, index
    safe = min(index, len(data) - 1)
    offset = index - safe
    index = safe
    nl = data.rfind(b"\n", 0, index)
    line_start = nl + 1
    line = data[:line_start].count(b"\n")
    try:
        column = len(data[line_start:index + 1].decode()) - 1
    except UnicodeDecodeError:
        column = index - line_start
    return line, column + offset


def boundary(b):
    return b < 128 or b >= 192


def char_span(data, offset):
    n = len(data)
    if offset == n:
        return offset, offset
    start = offset
    while start > 0 and not boundary(data[start]):
        start -= 1
    end = offset + 1
    while end < n and not boundary(data[end]):
        end += 1
    return start, end


def display(data, offset, text):
    start, end = char_span(data, offset)
    line, column = translate_position(data, start)
    number_text = str(line + 1)
    gutter = len(number_text)
    content = data.decode().split("\n")[line]
    highlight = min(end - start, max(0, len(content.encode()) - column))
    out = "TOML parse error at line %s, column %d\n" % (number_text, column + 1)
    out += " " * (gutter + 1) + "|\n"
    out += number_text + " | " + content + "\n"
    out += " " * (gutter + 1) + "|" + " " * (column + 1) + "^" + "^" * max(0, highlight - 1) + "\n"
    return out + text + "\n"


# --------------------------------------------------------------- serde

class Private(Exception):
    """A table whose first key is serde's private date-time marker."""


def to_tree(node):
    if isinstance(node, Table):
        for n, k in enumerate(node.items):
            if n == 0 and k == PRIVATE_KEY:
                raise Private()
        return ("table", {k: to_tree(v) for k, v in node.items.items()})
    if isinstance(node, TableArray):
        return ("array", [to_tree(t) for t in node.tables])
    if node.kind == "array":
        return ("array", [to_tree(v) for v in node.value])
    return (node.kind, node.value)


def load(data):
    """`toml::from_str::<toml::Value>` of UTF-8 bytes."""
    state = State()
    i = Input(data)
    try:
        document(state)(i)
    except Fail as e:
        return ("err", i.pos, display(data, i.pos, message(e)))
    state.finalize()
    try:
        return ("ok", to_tree(state.root))
    except Private:
        return ("private",)


def float_bits(f):
    return "%016x" % struct.unpack(">Q", struct.pack(">d", f))[0]
