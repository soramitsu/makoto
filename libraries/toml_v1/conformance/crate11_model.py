"""Transcription of the Rust crate `toml` 1.1.8 (toml_parser 1.1.5,
toml_datetime 1.1.2), read from the crate sources: which documents
`str::parse::<toml::Table>` accepts, the values it reads, and the text of the
error (`Display`), which Iroha prints.

The crate recovers from errors and keeps the FIRST ONE REPORTED, which is not
the first in the document: the token structure of the whole document is checked
first (`structure`), then keys, scalars and tables are decoded in order
(`Decoder`), then numbers are converted in the order of the sorted keys
(`to_tree`). The transcription stops at the first report; it follows recovery
only where the crate goes on without having reported anything.

`load(data)` returns `("ok", tree)`, `("err", text)` or `("private",)`, with
the tree of `crate08_model`. A date-time is given in the normal form of 0.8.23
(seconds always, no empty fraction): 1.1.8 keeps apart `07:32`, `07:32:00` and
`07:32:00.0`, which are the same time.
"""

import math

from crate08_model import rust_float

LIMIT = 80
PRIVATE_KEY = "$__toml_private_datetime"


class Report(Exception):
    """de/error.rs `Error::new`: the message; `start`, `end` are byte offsets."""

    def __init__(self, message, start=None, end=None):
        super().__init__(message)
        self.message, self.start, self.end = message, start, start if end is None else end


def display(data, e):
    out = ""
    if e.start is not None:
        line, column = translate_position(data, e.start)
        content = data.split(b"\n")[line]
        gutter = " " * (len(str(line + 1)) + 1) + "|"
        carets = max(1, min(e.end - e.start, max(0, len(content) - column)))
        out = (f"TOML parse error at line {line + 1}, column {column + 1}\n{gutter}\n"
               f"{line + 1} | {content.decode()}\n{gutter}{' ' * (column + 1)}{'^' * carets}\n")
    return out + e.message + "\n"


def translate_position(data, index):
    if not data:
        return 0, index
    safe = min(index, len(data) - 1)
    line_start = data.rfind(b"\n", 0, safe) + 1
    try:
        column = len(data[line_start:safe + 1].decode()) - 1
    except UnicodeDecodeError:
        column = safe - line_start
    return data.count(b"\n", 0, line_start), column + index - safe


# ------------------------------------------------------------ lexer/mod.rs

PUNCT = {46: "Dot", 61: "Equals", 44: "Comma", 91: "LeftSquare", 93: "RightSquare",
         123: "LeftCurly", 125: "RightCurly", 10: "Newline"}
ATOM_END = set(b".=,[]{} \t#\r\n")
# `lex_atom` stops at the start of any other token except a quote inside it
STRINGS = ("LiteralString", "BasicString", "MlLiteralString", "MlBasicString")


def find(data, pos, needles):
    best = None
    for n in needles:
        k = data.find(n, pos)
        if k >= 0 and (best is None or k < best):
            best = k
    return best


def lex(data):
    n = len(data)
    pos = 3 if data.startswith(b"\xef\xbb\xbf") else 0
    out = []
    while pos < n:
        start = pos
        b = data[pos]
        if b in PUNCT:
            kind, pos = PUNCT[b], pos + 1
        elif b in (32, 9):
            kind = "Whitespace"
            while pos < n and data[pos] in (32, 9):
                pos += 1
        elif b == 35:
            kind = "Comment"
            k = find(data, pos, (b"\r", b"\n"))
            pos = n if k is None else k
        elif b == 13:
            kind = "Newline"
            pos += 2 if data[pos + 1:pos + 2] == b"\n" else 1
        elif b == 39:
            if data.startswith(b"'''", pos):
                kind = "MlLiteralString"
                k = data.find(b"'''", pos + 3)
                pos = n if k < 0 else k + 3
                for _ in range(2):
                    if data[pos:pos + 1] == b"'":
                        pos += 1
                    else:
                        break
            else:
                kind = "LiteralString"
                k = find(data, pos + 1, (b"'", b"\n"))
                pos = n if k is None else (k + 1 if data[k] == 39 else k)
        elif b == 34:
            ml = data.startswith(b'"""', pos)
            kind = "MlBasicString" if ml else "BasicString"
            close = b'"""' if ml else b'"'
            pos += len(close)
            while True:
                k = find(data, pos, (close, b"\\") if ml else (close, b"\\", b"\n"))
                if k is None:
                    pos = n
                    break
                if data[k] == 34:
                    pos = k + len(close)
                    break
                if data[k] == 10:
                    pos = k
                    break
                pos = k + 1
                if data[pos:pos + 1] in (b"\\", b'"'):
                    pos += 1
            if ml:
                for _ in range(2):
                    if data[pos:pos + 1] == b'"':
                        pos += 1
                    else:
                        break
        else:
            kind = "Atom"
            while pos < n and data[pos] not in ATOM_END:
                pos += 1
        out.append((kind, start, pos))
    out.append(("Eof", n, n))
    return out


# --------------------------------------------------------- decoder/ws.rs

def non_eol(b):
    return b == 9 or 0x20 <= b <= 0x7E or b >= 0x80


CR = "carriage return must be followed by newline, expected newline"


# ----------------------------------------------------- decoder/string.rs
# Each decoder gets the token `raw` and its offset `at`.

def basic_unescaped(b):
    return b in (32, 9, 0x21) or 0x23 <= b <= 0x5B or 0x5D <= b <= 0x7E or b >= 0x80


def literal_char(b):
    return b == 9 or 0x20 <= b <= 0x26 or 0x28 <= b <= 0x7E or b >= 0x80


ESCAPES = {98: 8, 101: 0x1B, 102: 12, 110: 10, 114: 13, 116: 9, 92: 92, 34: 34}
HEXDIGITS = b"0123456789ABCDEFabcdef"
UNICODE = ", expected unicode hexadecimal value"


def escape_seq_char(raw, i, end, at, out):
    b = raw[i] if i < end else None
    if b in ESCAPES:
        out.append(ESCAPES[b])
        return i + 1
    digits = {120: 2, 117: 4, 85: 8}.get(b)
    if digits is None:
        raise Report("missing escaped value, expected `b`, `e`, `f`, `n`, `r`, `\\`, `\"`, `x`, `u`, `U`", at + i)
    i += 1
    k = i
    while k < end and k < i + digits and raw[k] in HEXDIGITS:
        k += 1
    if k != i + digits:
        raise Report("too few unicode value digits" + UNICODE, at + k)
    code = int(raw[i:k], 16)
    if code > 0x10FFFF or 0xD800 <= code <= 0xDFFF:
        raise Report("invalid value" + UNICODE, at + i)
    out.extend(chr(code).encode())
    return k


def strip(raw, at, delim, what):
    """The offsets in `raw` of what stands between the delimiters."""
    quote = f", expected `{chr(delim[0])}`"
    if not raw.startswith(delim):
        raise Report(what + quote, at)
    start = len(delim)
    if len(delim) == 3:
        if raw[start:start + 1] == b"\n":
            start += 1
        elif raw[start:start + 2] == b"\r\n":
            start += 2
    if len(raw) - start < len(delim) or not raw.endswith(delim):
        raise Report(what + quote, at + len(raw))
    return start, len(raw) - len(delim)


def decode_literal(raw, at):
    start, end = strip(raw, at, b"'", "invalid literal string")
    for i in range(start, end):
        if not literal_char(raw[i]):
            raise Report("invalid literal string, expected non-single-quote visible characters", at + i)
    return raw[start:end]


def decode_ml_literal(raw, at):
    what = "invalid multi-line literal string"
    start, end = strip(raw, at, b"'''", what)
    for i in range(start, end):
        b = raw[i]
        if b in (39, 10):
            continue
        if b == 13:
            if i + 1 >= end or raw[i + 1] != 10:
                raise Report(CR, at + i + 1)
        elif not literal_char(b):
            raise Report(what + ", expected non-single-quote characters", at + i)
    return raw[start:end]


def decode_basic(raw, at):
    what = "invalid basic string"
    i, end = strip(raw, at, b'"', what)
    out = bytearray()
    while i < end:
        if basic_unescaped(raw[i]):
            out.append(raw[i])
            i += 1
        elif raw[i] == 92:
            i = escape_seq_char(raw, i + 1, end, at, out)
        else:
            k = i
            while k < end and not basic_unescaped(raw[k]) and raw[k] != 92:
                k += 1
            raise Report(what + ", expected non-double-quote visible characters, `\\`", at + i, at + k)
    return bytes(out)


def decode_ml_basic(raw, at):
    what = "invalid multi-line basic string"
    i, end = strip(raw, at, b'"""', what)
    out = bytearray()
    while i < end:
        b = raw[i]
        if basic_unescaped(b) or b in (34, 10):
            out.append(b)
            i += 1
        elif b == 92:
            i += 1
            if i < end and raw[i] in (32, 9, 13, 10):
                i = escaped_newline(raw, i, end, at)
            else:
                i = escape_seq_char(raw, i, end, at, out)
        elif b == 13:
            if i + 1 >= end or raw[i + 1] != 10:
                raise Report(CR, at + i + 1)
            out.extend(b"\r\n")
            i += 2
        else:
            k = i
            while k < end and not basic_unescaped(raw[k]) and raw[k] not in (34, 10, 92, 13):
                k += 1
            raise Report(what + ", expected `\\`, characters", at + i, at + k)
    return bytes(out)


def escaped_newline(raw, i, end, at):
    while i < end and raw[i] in (32, 9):
        i += 1
    if i < end and raw[i] == 10:
        i += 1
    elif i < end and raw[i] == 13:
        i += 1
        if i >= end or raw[i] != 10:
            raise Report(CR, at + i)
        i += 1
    else:
        raise Report("invalid multi-line basic string, expected newline", at + i)
    while i < end:
        if raw[i] in (32, 9, 10):
            i += 1
        elif raw[i] == 13:
            if i + 1 >= end or raw[i + 1] != 10:
                raise Report(CR, at + i + 1)
            i += 2
        else:
            break
    return i


def unquoted_char(b):
    return 48 <= b <= 57 or 65 <= b <= 90 or 97 <= b <= 122 or b in (45, 95)


def decode_key(kind, raw, at):
    letters = ", expected letters, numbers, `-`, `_`"
    if kind == "LiteralString":
        return decode_literal(raw, at).decode()
    if kind == "BasicString":
        return decode_basic(raw, at).decode()
    if kind in ("MlLiteralString", "MlBasicString"):
        name = "literal" if kind == "MlLiteralString" else "basic"
        raise Report(f"keys cannot be multi-line {name} strings, expected basic string, literal string", at, at + len(raw))
    if not raw:
        raise Report("unquoted keys cannot be empty" + letters, at)
    for i, b in enumerate(raw):
        if not unquoted_char(b):
            k = i
            while k < len(raw) and not unquoted_char(raw[k]):
                k += 1
            raise Report("invalid unquoted key" + letters, at + i, at + k)
    return raw.decode()


# ----------------------------------------------------- decoder/scalar.rs

NOTHING = ", expected nothing"
RADIX = {120: (16, HEXDIGITS, "hexadecimal"), 111: (8, b"01234567", "octal"), 98: (2, b"01", "binary"), 100: (10, b"0123456789", "integer")}


def is_digit(b):
    return 48 <= b <= 57


def decode_scalar(kind, raw, at):
    if kind == "LiteralString":
        return "string", decode_literal(raw, at).decode()
    if kind == "BasicString":
        return "string", decode_basic(raw, at).decode()
    if kind == "MlLiteralString":
        return "string", decode_ml_literal(raw, at).decode()
    if kind == "MlBasicString":
        return "string", decode_ml_basic(raw, at).decode()
    if not raw:
        raise invalid(raw, at)
    first = raw[0]
    if not is_digit(first) and b" " in raw:
        raise invalid(raw, at)
    if first in b"+-":
        return decode_sign_prefix(raw, at)
    if first == 48:
        return decode_zero_prefix(raw, 0, raw, at)
    if is_digit(first) or first == 95:
        return decode_number(raw, 0, raw, at)
    if first == 46:
        ensure_float(raw, 0, at)
        return "float", separators(raw, 0, True, at)
    for letters, symbol, name, out in ((b"tT", b"true", "boolean", ("boolean", True)), (b"fF", b"false", "boolean", ("boolean", False)),
                                       (b"iI", b"inf", "float", ("float", "inf")), (b"nN", b"nan", "float", ("float", "nan"))):
        if first in letters:
            if raw != symbol:
                raise Report(f"invalid {name}, expected `{symbol.decode()}`", at, at + len(raw))
            return out
    raise invalid(raw, at)


def invalid(raw, at):
    for quote in (b"'''", b'"""', b"'", b'"'):
        if raw.endswith(quote):
            return Report(f"missing opening quote, expected `{quote.decode()}`", at)
    return Report("string values must be quoted, expected literal string", at, at + len(raw))


def decode_sign_prefix(raw, at):
    value = raw[1:]
    if not value:
        raise invalid(raw, at)
    first = value[0]
    if first in b"+-":
        raise Report("redundant numeric sign" + NOTHING, at + 1, at + 2)
    if first == 48:
        return decode_zero_prefix(value, 1, raw, at)
    if is_digit(first) or first == 95:
        return decode_number(value, 1, raw, at)
    if first == 46:
        ensure_float(raw, 0, at)
        return "float", separators(raw, 0, True, at)
    if first in b"iInN":
        symbol = "inf" if first in b"iI" else "nan"
        if value.decode() != symbol:
            raise Report(f"invalid float, expected `{symbol}`", at + 1, at + len(raw))
        return "float", raw.decode()
    raise invalid(raw, at)


def decode_zero_prefix(value, off, raw, at):
    """`value` is `raw[off:]`."""
    if len(value) == 1:
        return "integer", (separators(raw, 0, False, at), 10)
    letter = value[1]
    if letter in b"xXoObBdD":
        if b" " in value:
            raise invalid(raw, at)
        if off:
            raise Report("integers with a radix cannot be signed" + NOTHING, at, at + 1)
        lower = letter | 32
        if lower == 100:
            raise Report("redundant integer number prefix" + NOTHING, at, at + 2)
        if letter != lower:
            raise Report(f"radix must be lowercase, expected `0{chr(lower)}`", at, at + 2)
        base, valid, name = RADIX[letter]
        i = 2
        if value[2:3] in (b"+", b"-"):
            raise Report("unexpected sign" + NOTHING, at + 2, at + 3)
        for k in range(i, len(value)):
            if value[k] not in valid and value[k] != 95:
                raise Report(f"invalid {name} number", at + k)
        return "integer", (separators(value, 2, False, at), base)
    return decode_number(value, off, raw, at)


def decode_number(value, off, raw, at):
    end = 0
    while end < len(value) and is_digit(value[end]):
        end += 1
    after = value[end:]
    zero = Report("unexpected leading zero" + NOTHING, at + off, at + off + 1)
    if not after:
        if value.startswith(b"0"):
            raise zero
        return "integer", (separators(raw, 0, False, at), 10)
    if after[0] in b"-:":
        return "datetime", raw
    if b" " in after:
        raise invalid(raw, at)
    if any(b in b".eE" for b in after):
        ensure_float(raw, off, at)
        return "float", separators(raw, 0, True, at)
    if after[0] == 95:
        if value.startswith(b"0"):
            raise zero
        return "integer", (separators(raw, 0, False, at), 10)
    raise invalid(raw, at)


def ensure_dec_uint(raw, i, zero_prefix, what, at):
    start = i
    count = 0
    while i < len(raw) and (is_digit(raw[i]) or raw[i] == 95):
        count += raw[i] != 95
        i += 1
    if count == 0:
        raise Report(f"invalid {what}, expected digits", at + start)
    if count > 1 and raw[start] == 48 and not zero_prefix:
        raise Report("unexpected leading zero" + NOTHING, at + start, at + start + 1)
    return i


def ensure_float(raw, i, at):
    i = ensure_dec_uint(raw, i, False, "mantissa", at)
    if raw[i:i + 1] == b".":
        i = ensure_dec_uint(raw, i + 1, True, "fraction", at)
    if raw[i:i + 1] in (b"e", b"E"):
        i += 1
        if raw[i:i + 1] in (b"+", b"-"):
            i += 1
        i = ensure_dec_uint(raw, i, True, "exponent", at)
    if i != len(raw):
        raise Report("invalid float" + NOTHING, at + i, at + len(raw))


def separators(raw, pos, floating, at):
    """decode_float_or_integer on `raw[pos:]`: `_` only between digits, then dropped."""
    def digit(b):
        return is_digit(b) if floating else b in HEXDIGITS
    begin, out = pos, bytearray()
    while pos < len(raw):
        k = raw.find(b"_", pos)
        end = len(raw) if k < 0 else k
        out += raw[pos:end]
        if k >= 0:
            bad = not digit(raw[end - 1]) if end > pos else pos == begin
            if bad or end + 1 >= len(raw) or not digit(raw[end + 1]):
                raise Report("`_` may only go between digits" + NOTHING, at + end, at + end + 1)
            end += 1
        pos = end
    return bytes(out).decode()


# ------------------------------------------------- toml_datetime 1.1.2

def lex_datetime(raw):
    kinds = {45: "-", 58: ":", 84: "T", 116: "T", 32: " ", 90: "Z", 122: "Z", 43: "+", 46: "."}
    out, i = [], 0
    while i < len(raw):
        if is_digit(raw[i]):
            k = i
            while k < len(raw) and is_digit(raw[k]):
                k += 1
            out.append(("9", raw[i:k]))
            i = k
        elif raw[i] in kinds:
            out.append((kinds[raw[i]], raw[i:i + 1]))
            i += 1
        else:
            out.append(("?", raw[i:]))
            i = len(raw)
    return out


def parse_datetime(raw):
    """The text of the date-time in 0.8.23's form, or ValueError(message)."""
    tokens = lex_datetime(raw)
    at = 0

    def need(kind, message):
        nonlocal at
        if at >= len(tokens) or tokens[at][0] != kind:
            raise ValueError(message)
        at += 1
        return tokens[at - 1][1]

    def peek():
        return tokens[at][0] if at < len(tokens) else None

    def check(good, message):
        if not good:
            raise ValueError(message)

    text = ""
    date = False
    need("9", "invalid datetime, expected year or hour")
    if peek() == "-":
        date = True
        year = tokens[0][1]
        at += 1
        month = need("9", "invalid date, expected month")
        need("-", "invalid date, expected `-` (MM-DD)")
        day = need("9", "invalid date, expected day")
        check(len(year) == 4, "invalid date, expected a four-digit year (YYYY)")
        check(len(month) == 2, "invalid date, expected a two-digit month (MM)")
        check(len(day) == 2, "invalid date, expected a two-digit day (DD)")
        y, m, d = int(year), int(month), int(day)
        check(1 <= m <= 12, "invalid date, expected month between 01 and 12")
        leap = y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)
        most = (29 if leap else 28) if m == 2 else 30 if m in (4, 6, 9, 11) else 31
        check(1 <= d <= most, f"invalid date, expected day between 01 and {most}")
        text = "%04d-%02d-%02d" % (y, m, d)
    elif peek() == ":":
        at = 0
    else:
        raise ValueError("invalid datetime, expected `-` (YYYY-MM) or `:` (HH:MM)")
    timed = not date
    if date and at < len(tokens):
        check(peek() in ("T", " "), "invalid date-time, expected `T` between date and time")
        at += 1
        timed = True
        text += "T"
    if timed:
        hour = need("9", "invalid time, expected hour")
        need(":", "invalid time, expected `:` (HH:MM)")
        minute = need("9", "invalid time, expected minute")
        second, nanos = b"00", b""
        if peek() == ":":
            at += 1
            second = need("9", "invalid time, expected second")
            if peek() == ".":
                at += 1
                nanos = need("9", "invalid time, expected nanosecond")
        check(len(hour) == 2, "invalid time, expected a two-digit hour (HH)")
        check(len(minute) == 2, "invalid time, expected a two-digit minute (MM)")
        check(len(second) == 2, "invalid time, expected a two-digit second (SS)")
        check(int(hour) <= 23, "invalid time, expected hour between 00 and 23")
        check(int(minute) <= 59, "invalid time, expected minute between 00 and 59")
        check(int(second) <= 60, "invalid time, expected second between 00 and 60")
        text += "%02d:%02d:%02d" % (int(hour), int(minute), int(second))
        fraction = (nanos[:9] + b"000000000")[:9].decode().rstrip("0")
        if fraction:
            text += "." + fraction
    if date and timed and at < len(tokens):
        if peek() == "Z":
            at += 1
            text += "Z"
        elif peek() in ("+", "-"):
            sign = -1 if peek() == "-" else 1
            at += 1
            hours = need("9", "invalid offset, expected hour")
            need(":", "invalid offset, expected `:` (HH:MM)")
            minutes = need("9", "invalid offset, expected minute")
            check(len(hours) == 2, "invalid offset, expected a two-digit hour (HH)")
            check(len(minutes) == 2, "invalid offset, expected a two-digit minute (MM)")
            check(int(hours) <= 23, "invalid offset, expected hours between 00 and 23")
            check(int(minutes) <= 59, "invalid offset, expected minutes between 00 and 59")
            total = sign * (int(hours) * 60 + int(minutes))
            text += "%s%02d:%02d" % ("-" if total < 0 else "+", abs(total) // 60, abs(total) % 60)
        else:
            raise ValueError("invalid offset, expected `Z`, +OFFSET, -OFFSET")
    check(at == len(tokens), "invalid datetime")
    return text


# ------------------------------------------- toml_parser parser/document.rs

class Structure:
    """The first pass: tokens to events `(kind, start, end, encoding)`."""

    def __init__(self, data):
        self.data = data
        self.tokens = lex(data)
        self.at = 0
        self.depth = 0
        self.events = []

    def emit(self, kind, start, end, encoding=None):
        self.events.append((kind, start, end, encoding))

    def next(self):
        """The next token; past the end, the end again (a comment may have taken it)."""
        self.at += 1
        return self.tokens[min(self.at, len(self.tokens)) - 1]

    def kind(self, k=0):
        return self.tokens[self.at + k][0] if self.at + k < len(self.tokens) else None

    def opt(self, kind):
        if self.kind() == kind:
            return self.next()
        return None

    def before(self, message, token):
        return Report(message, token[1])

    def previous(self, skip=("Whitespace", "Comment", "Newline", "Eof")):
        """The end of the last token so far that is not in `skip`."""
        for token in reversed(self.tokens[:self.at]):
            if token[0] not in skip:
                return token[2]
        return 0

    # ValidateWhitespace
    def newline(self, token):
        if self.data[token[1]:token[2]] == b"\r":
            raise Report(CR, token[2])

    def comment(self, token):
        for i in range(token[1], token[2]):
            if not non_eol(self.data[i]):
                raise Report("invalid comment character, expected printable characters", i)
        after = self.next()
        if after[0] == "Newline":
            self.newline(after)
        else:
            assert after[0] == "Eof"

    def key_token(self, token):
        self.emit("key", token[1], token[2], token[0])

    def fake_key(self, at):
        self.emit("key", at, at, "Atom")

    def dot_keys(self):
        """opt_dot_keys: False when a key was missing after a dot."""
        self.opt("Whitespace")
        while self.opt("Dot"):
            self.emit("dot", 0, 0)
            while True:
                token = self.next()
                if token[0] == "Whitespace":
                    continue
                if token[0] == "Dot":
                    self.fake_key(token[1])
                    self.emit("dot", 0, 0)
                    continue
                if token[0] in STRINGS + ("Atom",):
                    self.key_token(token)
                    self.opt("Whitespace")
                    break
                self.fake_key(token[1])
                self.at -= 1
                return False
        return True

    def header_key(self):
        while True:
            token = self.next()
            if token[0] == "Whitespace":
                continue
            if token[0] == "Dot":
                self.fake_key(token[1])
                self.emit("dot", 0, 0)
                continue
            if token[0] in STRINGS + ("Atom",):
                self.key_token(token)
                return self.dot_keys()
            self.fake_key(token[1])
            self.at -= 1
            return False

    def table(self, opened):
        many = self.opt("LeftSquare") is not None
        self.emit("[[" if many else "[", opened[1], opened[2])
        self.opt("Whitespace")
        valid = self.header_key()
        self.opt("Whitespace")
        close = self.opt("RightSquare")
        if close is None:
            if valid:
                name = "array table, expected `]]`" if many else "table, expected `]`"
                raise Report("unclosed " + name, self.previous(("Whitespace",)))
            self.ignore_to_newline()
            return
        if many and self.opt("RightSquare") is None:
            raise Report("unclosed array table, expected `]`", close[2])
        self.emit("]", 0, 0)
        self.line_end()

    def ignore_to_newline(self):
        while True:
            token = self.next()
            if token[0] == "Comment":
                self.comment(token)
                return
            if token[0] == "Newline":
                self.newline(token)
                return
            if token[0] == "Eof":
                return

    def line_end(self):
        while True:
            token = self.next()
            if token[0] == "Whitespace":
                continue
            if token[0] == "Comment":
                self.comment(token)
            elif token[0] == "Newline":
                self.newline(token)
            elif token[0] != "Eof":
                raise self.before("unexpected key or value, expected newline, `#`", token)
            return

    def value(self):
        token = self.next()
        kind = token[0]
        if kind == "Equals":
            raise Report("extra `=`, expected nothing", token[1], token[2])
        if kind in ("Comment", "Comma", "Newline", "Eof", "Whitespace"):
            self.emit("scalar", token[1], token[1])
            self.at -= 1
        elif kind == "LeftCurly":
            self.inline_table(token)
        elif kind == "RightCurly":
            raise self.before("missing inline table opening, expected `{`", token)
        elif kind == "LeftSquare":
            self.array(token)
        elif kind == "RightSquare":
            raise self.before("missing array opening, expected `[`", token)
        else:
            self.scalar(token)

    def scalar(self, token):
        start, end = token[1], token[2]
        if token[0] in ("Dot", "Atom"):
            while True:
                if self.kind() in ("Dot", "Atom"):
                    end = self.next()[2]
                elif self.kind() == "Whitespace" and self.kind(1) == "Atom":
                    self.next()
                    end = self.next()[2]
                else:
                    break
        self.emit("scalar", start, end, token[0] if token[0] in STRINGS else None)

    def enter(self, token):
        self.depth += 1
        if self.depth > LIMIT:
            raise Report("cannot recurse further; max recursion depth met", token[1], token[2])

    def array(self, opened):
        self.enter(opened)
        self.emit("array", opened[1], opened[2])
        comma = False  # NeedsComma
        while True:
            token = self.next()
            kind = token[0]
            if kind == "Comment":
                self.comment(token)
            elif kind == "Whitespace":
                pass
            elif kind == "Newline":
                self.newline(token)
            elif kind == "Eof":
                raise Report("unclosed array, expected `]`", self.previous())
            elif kind == "Comma":
                if not comma:
                    raise Report("extra comma in array, expected value", token[1], token[2])
                comma = False
            elif kind == "Equals":
                raise Report("unexpected `=` in array, expected value, `]`", token[1], token[2])
            elif kind == "RightSquare":
                self.emit("]", 0, 0)
                self.depth -= 1
                return
            elif comma:
                raise self.before("missing comma between array elements, expected `,`", token)
            elif kind == "RightCurly":
                raise self.before("missing inline table opening, expected `{`", token)
            else:
                if kind == "LeftCurly":
                    self.inline_table(token)
                elif kind == "LeftSquare":
                    self.array(token)
                else:
                    self.scalar(token)
                comma = True

    def inline_table(self, opened):
        self.enter(opened)
        self.emit("inline", opened[1], opened[2])
        wants = {"key": "key", "equals": "`=`", "value": "value", "comma": "`,`"}
        state = "key"
        while True:
            token = self.next()
            kind = token[0]
            expected = ", expected " + wants[state]
            if kind == "Comment":
                self.comment(token)
            elif kind == "Whitespace":
                pass
            elif kind == "Newline":
                self.newline(token)
            elif kind == "Eof":
                raise Report("unclosed inline table, expected `}`", self.previous())
            elif kind == "Comma":
                if state != "comma":
                    raise self.before("extra comma in inline table" + expected, token)
                self.emit(",", 0, 0)
                state = "key"
            elif kind == "Equals":
                if state in ("value", "comma"):
                    raise self.before("extra assignment between key-value pairs" + expected, token)
                if state == "key":
                    self.fake_key(token[1])
                self.emit("=", 0, 0)
                state = "value"
            elif kind == "RightCurly":
                if state in ("equals", "value"):
                    self.emit("scalar", token[1], token[1], "LiteralString")
                self.emit("}", 0, 0)
                self.depth -= 1
                return
            elif kind in ("LeftCurly", "LeftSquare") and state in ("key", "comma"):
                raise self.before("missing key for inline table element" + expected, token)
            elif kind == "RightSquare":
                if state == "value":
                    raise self.before("missing array opening, expected `[`", token)
                raise self.before("invalid inline table element" + expected, token)
            elif state == "equals":
                raise self.before("missing assignment between key-value pairs" + expected, token)
            elif state == "comma":
                raise self.before("missing comma between key-value pairs" + expected, token)
            elif state == "value":
                if kind == "LeftCurly":
                    self.inline_table(token)
                elif kind == "LeftSquare":
                    self.array(token)
                else:
                    self.scalar(token)
                state = "comma"
            else:
                self.keys_from(token)
                state = "equals"

    def keys_from(self, token):
        """A dotted key whose first token is `token`, perhaps a dot."""
        if token[0] == "Dot":
            self.fake_key(token[1])
            self.at -= 1
        else:
            self.key_token(token)
        self.dot_keys()

    def document(self):
        while True:
            token = self.next()
            kind = token[0]
            if kind == "Eof":
                return self.events
            if kind == "LeftSquare":
                self.table(token)
            elif kind == "RightSquare":
                raise self.before("missing table open, expected `[`", token)
            elif kind in ("Comma", "RightCurly", "LeftCurly"):
                raise self.before("invalid key-value pair, expected key", token)
            elif kind == "Whitespace":
                pass
            elif kind == "Newline":
                self.newline(token)
            elif kind == "Comment":
                self.comment(token)
            else:
                if kind == "Equals":
                    self.fake_key(token[1])
                else:
                    self.keys_from(token)
                    self.opt("Whitespace")
                    if self.opt("Equals") is None:
                        what = "missing value for key" if kind == "Dot" else "key with no value"
                        raise Report(what + ", expected `=`", self.tokens[self.at][1])
                self.emit("=", 0, 0)
                self.opt("Whitespace")
                self.value()
                self.line_end()


def structure(data):
    return Structure(data).document()


# ------------------ toml de/parser/{document,inline_table,array,key,value}.rs

class Table:
    def __init__(self, implicit=False, dotted=False, inline=False):
        self.items = {}
        self.implicit, self.dotted, self.inline = implicit, dotted, inline


class Array:
    def __init__(self, of_tables=False):
        self.items = []
        self.of_tables = of_tables


def type_str(node):
    if isinstance(node, Table):
        return "table"
    return "array" if isinstance(node, Array) else node[1]


class Decoder:
    """The second pass. A key is `(text, start, end)`."""

    def __init__(self, data, events):
        self.data = data
        self.events = events
        self.at = 0
        self.root = Table()
        self.current = Table()
        self.header = None

    def next(self):
        self.at += 1
        return self.events[self.at - 1]

    def key(self, event):
        path = []
        while True:
            _, start, end, encoding = event
            path.append((decode_key(encoding, self.data[start:end], start), start, end))
            if self.at >= len(self.events) or self.events[self.at][0] != "dot":
                break
            self.at += 1
            event = self.next()
        if LIMIT <= len(path) - 1:
            raise Report("recursion limit")
        return path

    def value(self, event):
        kind, start, end, encoding = event
        if kind == "inline":
            return self.inline_table()
        if kind == "array":
            out = Array()
            while True:
                event = self.next()
                if event[0] == "]":
                    return out
                out.items.append(self.value(event))
        what, out = decode_scalar(encoding, self.data[start:end], start)
        if what == "datetime":
            try:
                out = parse_datetime(out)
            except ValueError as e:
                raise Report(str(e), start, end)
        return ("scalar", what, out, start, end)

    def inline_table(self):
        out = Table(inline=True)
        path = v = None
        while True:
            event = self.next()
            if event[0] == "key":
                path = self.key(event)
            elif event[0] in (",", "}"):
                if path is not None:
                    self.inline_pair(out, path, v)
                path = v = None
                if event[0] == "}":
                    return out
            elif event[0] != "=":
                v = self.value(event)

    def duplicate(self, key):
        return Report("duplicate key", key[1], key[2])

    def extend(self, name, key):
        return Report(f"cannot extend value of type {name} with a dotted key", key[1], key[2])

    def inline_pair(self, root, full, v):
        path, k = full[:-1], full[-1]
        table = root
        for p in path:
            child = table.items.get(p[0])
            if child is None:
                child = Table(implicit=True, dotted=True, inline=True)
                table.items[p[0]] = child
            elif not isinstance(child, Table):
                raise self.extend(type_str(child), p)
            elif not child.implicit:
                raise self.duplicate(p)
            table = child
        if table.dotted == (not path) or k[0] in table.items:
            raise self.duplicate(k)
        table.items[k[0]] = v

    def descend(self, table, path, dotted):
        for p in path:
            child = table.items.get(p[0])
            if child is None:
                child = Table(implicit=True, dotted=dotted)
                table.items[p[0]] = child
            elif isinstance(child, Array):
                if not child.of_tables:
                    raise self.extend("array", p)
                child = child.items[-1]
            elif isinstance(child, Table):
                if child.inline:
                    raise self.extend("inline table", p)
                if dotted and child.implicit:
                    child.dotted = True
                if dotted and not child.implicit:
                    raise self.duplicate(p)
            else:
                raise self.extend(type_str(child), p)
            table = child
        return table

    def capture_key_value(self, full, v):
        path, k = full[:-1], full[-1]
        parent = self.descend(self.current, path, bool(path))
        if (path and not parent.implicit) or k[0] in parent.items:
            raise self.duplicate(k)
        parent.items[k[0]] = v

    def finish_table(self):
        table, self.current = self.current, Table()
        if self.header is None:
            self.root = table
            return
        (path, many), self.header = self.header, None
        parent = self.descend(self.root, path[:-1], False)
        k = path[-1]
        if many:
            entry = parent.items.setdefault(k[0], Array(of_tables=True))
            if not isinstance(entry, Array) or not entry.of_tables:
                raise self.duplicate(k)
            entry.items.append(table)
        else:
            assert k[0] not in parent.items
            parent.items[k[0]] = table

    def start_table(self, path, many):
        if not many:
            parent = self.descend(self.root, path[:-1], False)
            entry = parent.items.pop(path[-1][0], None)
            if entry is not None:
                if not (isinstance(entry, Table) and entry.implicit and not entry.dotted):
                    raise self.duplicate(path[-1])
                self.current = entry
        self.current.implicit = False
        self.current.dotted = False
        self.header = (path, many)

    def document(self):
        while self.at < len(self.events):
            event = self.next()
            if event[0] == "key":
                path = self.key(event)
                assert self.next()[0] == "="
                self.capture_key_value(path, self.value(self.next()))
            else:
                self.finish_table()
                path = self.key(self.next())
                assert self.next()[0] == "]"
                self.start_table(path, event[0] == "[[")
        self.finish_table()
        return self.root


# ----------------------------- deserialize into toml::Table (value.rs)

class Private(Exception):
    pass


def to_tree(node, root=False):
    """The map is a BTreeMap: keys are visited in the order of their bytes."""
    if isinstance(node, Table):
        items = sorted(node.items.items(), key=lambda kv: kv[0].encode())
        if items and items[0][0] == PRIVATE_KEY and not root:
            raise Private()
        done = {k: to_tree(v) for k, v in items}
        return ("table", {k: done[k] for k in node.items})
    if isinstance(node, Array):
        return ("array", [to_tree(v) for v in node.items])
    _, kind, out, start, end = node
    if kind == "integer":
        text, radix = out
        try:  # `0x` leaves no digit and `1_a` a letter; Rust's from_str_radix fails too
            n = int(text, radix)
        except ValueError:
            n = None
        if n is not None and -2**63 <= n < 2**63:
            return ("integer", n)
        if n is None or not -2**127 <= n < 2**128:
            message = "integer number overflowed"
        elif 0 <= n < 2**64:
            message = "u64 value was too large"
        else:
            message = f"invalid type: integer `{n}` as {'i128' if n < 2**127 else 'u128'}, expected any valid TOML value"
        raise Report(message, start, end)
    if kind == "float":
        f = float(out) if "n" in out else rust_float(out.encode())
        if math.isinf(f) and "inf" not in out:
            raise Report("floating-point number overflowed", start, end)
        return ("float", f)
    return (kind, out)


def load(data):
    try:
        return ("ok", to_tree(Decoder(data, structure(data)).document(), root=True))
    except Report as e:
        return ("err", display(data, e))
    except Private:
        return ("private",)
