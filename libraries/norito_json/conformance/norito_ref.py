"""Independent reference for Norito's strict JSON validator at Iroha 8ad73c5c.

Written from the Rust source at 8ad73c5c974e609edd93109c140121a3a1d8a8a2, not
from the Makoto library:

  crates/norito/src/lib.rs            validate_json_at_depth, Parser (preflight_value,
                                      lexical_preflight_error, parse_primitive,
                                      skip_value_at_depth, finish_document), Error
  crates/norito/src/json/preflight.rs Scanner
  crates/norito/src/json/number.rs    scan, parse
  core 1.99.1 (the toolchain that revision pins)
                                      num/imp/dec2flt, str/validations.rs, str/error.rs,
                                      fmt Debug for str and char

It is a RE-IMPLEMENTATION. The Rust was not run, so agreement with this file is
agreement with one reading of the Rust, not with the Rust.

`check(data, root_depth)` returns None when the text is accepted, else a
`Refusal` that carries the Rust error variant, its fields and its texts.
"""

import sys
import unicodedata
from fractions import Fraction

sys.set_int_max_str_digits(0)

MAX_DEPTH = 32 + 1                      # core.rs MAX_VALUE_NESTING_DEPTH, lib.rs 679
WHITESPACE = b" \n\r\t"
DIGITS = b"0123456789"
F64_OVERFLOW = 2 ** 1024 - 2 ** 970     # halfway between f64::MAX and 2^1024; ties go up


class Refusal(Exception):
    """One `norito::json::Error` (or `Utf8Error`): variant name and fields in order."""

    def __init__(self, variant, **fields):
        super().__init__(variant, fields)
        self.variant = variant
        self.fields = fields

    def key(self):
        return (self.variant, tuple(self.fields.items()))

    def __eq__(self, other):
        return isinstance(other, Refusal) and self.key() == other.key()

    def __hash__(self):
        return hash(self.key())

    def __repr__(self):
        return f"{self.variant} {self.fields}"

    # ---- thiserror's Display

    def display(self):
        f = self.fields
        at = "at byte {byte} (line {line}, col {col})".format(**f) if "byte" in f else ""
        if self.variant == "WithPos":
            return f"JSON error: {f['msg']} {at}"
        if self.variant == "UnexpectedCharacter":
            return f"JSON error: unexpected character `{chr(f['found'])}` {at}"
        if self.variant == "TrailingCharacters":
            return f"JSON error: trailing characters {at}"
        if self.variant == "DuplicateField":
            return f"JSON error: duplicate field `{f['field']}`"
        if self.variant == "NestingDepthExceeded":
            return "{context} nesting depth {depth} exceeds limit {limit}".format(**f)
        if self.variant == "Message":
            return f["0"]
        if self.variant == "Utf8Error":
            if f["error_len"] is None:
                return f"incomplete utf-8 byte sequence from index {f['valid_up_to']}"
            return (f"invalid utf-8 sequence of {f['error_len']} bytes "
                    f"from index {f['valid_up_to']}")
        raise AssertionError(self.variant)

    # ---- derived Debug

    def debug(self):
        if self.variant == "Message":
            return f"Message({debug_str(self.fields['0'])})"
        parts = []
        for name, value in self.fields.items():
            if name == "found":
                text = f"Char({debug_char(chr(value))})"
            elif name == "error_len":
                text = "None" if value is None else f"Some({value})"
            elif isinstance(value, str):
                text = debug_str(value)
            else:
                text = str(value)
            parts.append(f"{name}: {text}")
        return f"{self.variant} {{ {', '.join(parts)} }}"

    def format_err_debug(self):
        """niue-fi-core/backend/src/iroha_client.rs 594."""
        display, debug = self.display(), self.debug()
        return display if display == debug else f"{display}; debug={debug}"


# ---------------------------------------------------------------- Debug escapes

# Python 3.12 carries Unicode 15.0 and Rust 1.99.1 carries 17.0. The corpus keeps to
# characters whose class is the same in both.
_ESCAPED = {"Cc", "Cf", "Cn", "Co", "Cs", "Zs", "Zl", "Zp", "Mn", "Me"}


def _escape(c, single, double):
    if c == '"' and double or c == "'" and single or c == "\\":
        return "\\" + c
    if c in "\n\t\r\0":
        return {"\n": "\\n", "\t": "\\t", "\r": "\\r", "\0": "\\0"}[c]
    if " " <= c <= "~" or c in "\uff9e\uff9f":
        return c
    if unicodedata.category(c) in _ESCAPED:
        return "\\u{%x}" % ord(c)
    return c


def debug_str(s):
    return '"' + "".join(_escape(c, False, True) for c in s) + '"'


def debug_char(c):
    return "'" + _escape(c, True, False) + "'"


# ---------------------------------------------------------------- str::from_utf8


def utf8_error(b):
    i, n = 0, len(b)

    def refuse(length):
        return Refusal("Utf8Error", valid_up_to=i, error_len=length)

    while i < n:
        first = b[i]
        if first < 128:
            i += 1
            continue
        if 0xC2 <= first <= 0xDF:
            ranges = [(0x80, 0xBF)]
        elif 0xE0 <= first <= 0xEF:
            second = {0xE0: (0xA0, 0xBF), 0xED: (0x80, 0x9F)}.get(first, (0x80, 0xBF))
            ranges = [second, (0x80, 0xBF)]
        elif 0xF0 <= first <= 0xF4:
            second = {0xF0: (0x90, 0xBF), 0xF4: (0x80, 0x8F)}.get(first, (0x80, 0xBF))
            ranges = [second, (0x80, 0xBF), (0x80, 0xBF)]
        else:
            return refuse(1)
        for k, (low, high) in enumerate(ranges, 1):
            if i + k >= n:
                return refuse(None)
            if not low <= b[i + k] <= high:
                return refuse(k)
        i += len(ranges) + 1
    return None


# ---------------------------------------------------------------- positions


def pos_from_offset(b, offset):
    line = col = 1
    for byte in b[:min(offset, len(b))]:
        if byte == 10:
            line, col = line + 1, 1
        else:
            col += 1
    return dict(byte=offset, line=line, col=col)


# ---------------------------------------------------------------- number.rs


def end_of_digits(b, i):
    while i < len(b) and b[i] in DIGITS:
        i += 1
    return i


class NumberIssue(Exception):
    pass


def scan_number(b, start):
    """`scan` with `ScanMode::Value`: (end, decimal), or NumberIssue(offset, kind)."""
    integer = start + (b[start:start + 1] == b"-")
    if b[integer:integer + 1] == b"0" and b[integer + 1:integer + 2].isdigit():
        raise NumberIssue(integer + 1, "LeadingZero")
    integer_end = end_of_digits(b, integer)
    if integer_end == integer:
        raise NumberIssue(integer, "Integer")
    end = integer_end
    if b[end:end + 1] == b".":
        fraction = end + 1
        end = end_of_digits(b, fraction)
        if end == fraction:
            raise NumberIssue(end, "Fraction")
    if b[end:end + 1] in (b"e", b"E"):
        end += 1
        exponent = end + (b[end:end + 1] in (b"+", b"-"))
        end = end_of_digits(b, exponent)
        if end == exponent:
            raise NumberIssue(end, "Exponent")
    return end, end != integer_end


def f64_is_finite(text):
    """`text.parse::<f64>()?.is_finite()` for a JSON number, by exact arithmetic.

    dec2flt rounds correctly, except that `parse_scientific` stops folding exponent
    digits once the running value has reached 0x10000.
    """
    text = text.lstrip(b"-")
    mantissa, _, exponent = text.replace(b"E", b"e").partition(b"e")
    whole, _, fraction = mantissa.partition(b".")
    folded = 0
    for digit in exponent.lstrip(b"+-"):
        if folded < 0x10000:
            folded = 10 * folded + digit - 48
    if exponent[:1] == b"-":
        folded = -folded
    digits = (whole + fraction).lstrip(b"0")
    if not digits:
        return True
    scale = folded - len(fraction)
    # digits * 10^scale has its leading digit at 10^(len + scale - 1).
    lead = len(digits) + scale - 1
    if lead > 330:
        return False
    if lead < 280:
        return True
    if len(digits) > 2000:              # a cut below 2000 digits cannot reach the threshold's
        scale += len(digits) - 2000     # 309 digits, except from exactly below: keep the rest
        digits = digits[:2000]          # out, which only lowers a value that is not equal to it
    return Fraction(int(digits)) * Fraction(10) ** scale < F64_OVERFLOW


# ---------------------------------------------------------------- preflight.rs

MESSAGES = {
    "UnexpectedEnd": "unexpected end of JSON",
    "TrailingArrayComma": "trailing comma in array",
    "TrailingObjectComma": "trailing comma in object",
    "ExpectedColon": "expected ':'",
    "InvalidArray": "invalid JSON array",
    "InvalidObject": "invalid JSON object",
    "InvalidString": "invalid JSON string",
    "InvalidEscape": "invalid JSON string escape",
    "InvalidUnicodeEscape": "invalid JSON Unicode escape",
    "UnexpectedLowSurrogate": "unexpected low surrogate",
    "InvalidNumber": "invalid JSON number",
    "LeadingZero": "leading zeros are not allowed in JSON numbers",
    "InvalidLiteral": "invalid JSON literal",
}


class Scanner:
    """`Scanner::run(ScanMode::ValuePrefix)` with `lexical_unbounded` limits."""

    def __init__(self, b, offset, root_depth):
        self.b, self.offset, self.root_depth = b, offset, root_depth
        self.frames = []                # [kind, entries]

    def refuse(self, syntax, offset=None):
        """`Parser::lexical_preflight_error` for a syntax error."""
        at = self.offset if offset is None else offset
        position = pos_from_offset(self.b, at)
        if syntax == "UnexpectedToken":
            raise Refusal("UnexpectedCharacter", found=self.b[at], **position)
        raise Refusal("WithPos", msg=MESSAGES[syntax], **position)

    def peek(self):
        return self.b[self.offset] if self.offset < len(self.b) else None

    def bump(self):
        byte = self.peek()
        if byte is not None:
            self.offset += 1
        return byte

    def expect(self, byte, syntax):
        if self.bump() != byte:
            self.refuse(syntax)

    def whitespace(self):
        while self.offset < len(self.b) and self.b[self.offset] in WHITESPACE:
            self.offset += 1

    def start_value(self):
        depth = self.root_depth + len(self.frames)
        if depth > MAX_DEPTH:
            raise Refusal("NestingDepthExceeded", depth=depth, limit=MAX_DEPTH,
                          context="JSON value")
        byte = self.peek()
        if byte is None:
            self.refuse("UnexpectedEnd")
        elif byte in b"{[":
            self.offset += 1
            self.frames.append([byte, 0])
        elif byte == 0x22:
            self.string()
        elif byte in b"tfn":
            self.literal({0x74: b"true", 0x66: b"false", 0x6E: b"null"}[byte])
        elif byte == 0x2D or byte in DIGITS:
            try:
                self.offset, _ = scan_number(self.b, self.offset)
            except NumberIssue as issue:
                offset, kind = issue.args
                self.refuse("LeadingZero" if kind == "LeadingZero" else "InvalidNumber", offset)
        else:
            self.refuse("UnexpectedToken")

    def literal(self, word):
        if self.b[self.offset:self.offset + len(word)] != word:
            self.refuse("InvalidLiteral")
        self.offset += len(word)

    def string(self):
        self.expect(0x22, "InvalidString")
        while True:
            byte = self.bump()
            if byte is None or byte < 0x20:
                self.refuse("InvalidString")
            if byte == 0x22:
                return
            if byte == 0x5C:
                escape = self.bump()
                if escape is None:
                    self.refuse("InvalidEscape")
                if escape == 0x75:
                    self.unicode_escape()
                elif escape not in b'"\\/bfnrt':
                    self.refuse("InvalidEscape")

    def unicode_escape(self):
        high = self.hex_quad()
        if 0xD800 <= high <= 0xDBFF:
            self.expect(0x5C, "InvalidUnicodeEscape")
            self.expect(0x75, "InvalidUnicodeEscape")
            if not 0xDC00 <= self.hex_quad() <= 0xDFFF:
                self.refuse("InvalidUnicodeEscape")
        elif 0xDC00 <= high <= 0xDFFF:
            self.refuse("UnexpectedLowSurrogate", max(self.offset - 1, 0))

    def hex_quad(self):
        value = 0
        for _ in range(4):
            digit = self.bump()
            if digit is None or digit not in b"0123456789abcdefABCDEF":
                self.refuse("InvalidUnicodeEscape")
            value = value * 16 + int(chr(digit), 16)
        return value

    def run(self):
        self.whitespace()
        self.start_value()
        while self.frames:
            self.whitespace()
            frame = self.frames[-1]
            array = frame[0] == 0x5B
            end = 0x5D if array else 0x7D
            if frame[1] != 0 and self.peek() != end:
                self.expect(0x2C, "InvalidArray" if array else "InvalidObject")
                self.whitespace()
                if self.peek() == end:
                    self.refuse("TrailingArrayComma" if array else "TrailingObjectComma")
            if self.peek() == end:
                self.offset += 1
                self.frames.pop()
                continue
            frame[1] += 1
            if not array:
                self.string()
                self.whitespace()
                if self.peek() != 0x3A:
                    self.refuse("ExpectedColon")
                self.offset += 1
                self.whitespace()
            self.start_value()
        return self.offset


# ---------------------------------------------------------------- lib.rs Parser


class Walk:
    """`skip_value_at_depth` after its preflight, so the text is lexically sound here."""

    def __init__(self, b):
        self.b, self.i = b, 0

    def whitespace(self):
        while self.i < len(self.b) and self.b[self.i] in WHITESPACE:
            self.i += 1

    def peek(self):
        return self.b[self.i] if self.i < len(self.b) else None

    def take(self, byte):
        self.whitespace()
        if self.peek() == byte:
            self.i += 1
            return True
        return False

    def refuse(self, message):
        raise Refusal("WithPos", msg=message, **pos_from_offset(self.b, self.i))

    def string(self):
        """The decoded string at the cursor, as a Python str (code points)."""
        assert self.b[self.i] == 0x22
        self.i += 1
        out = []
        while True:
            byte = self.b[self.i]
            if byte == 0x22:
                self.i += 1
                return "".join(out)
            if byte != 0x5C:
                width = 1 if byte < 0x80 else 2 if byte < 0xE0 else 3 if byte < 0xF0 else 4
                out.append(self.b[self.i:self.i + width].decode("utf-8"))
                self.i += width
                continue
            escape = self.b[self.i + 1]
            self.i += 2
            if escape != 0x75:
                out.append({0x62: "\b", 0x66: "\f", 0x6E: "\n", 0x72: "\r", 0x74: "\t"}
                           .get(escape, chr(escape)))
                continue
            value = int(self.b[self.i:self.i + 4], 16)
            self.i += 4
            if 0xD800 <= value <= 0xDBFF:
                low = int(self.b[self.i + 2:self.i + 6], 16)
                self.i += 6
                value = 0x10000 + ((value - 0xD800) << 10) + (low - 0xDC00)
            out.append(chr(value))

    def object_key(self):
        self.whitespace()
        key = self.string()
        assert self.take(0x3A)
        return key

    def number(self):
        end, decimal = scan_number(self.b, self.i)
        text = self.b[self.i:end]
        self.i = end
        if decimal or text == b"-0":
            if not f64_is_finite(text):
                self.refuse("NaN/Inf")
        elif text[:1] == b"-":
            if int(text) < -2 ** 63:
                self.refuse("integer out of range")
        elif int(text) >= 2 ** 128:
            self.refuse("integer out of range")

    def separator(self, end):
        if self.take(0x2C):
            self.whitespace()
            return True
        assert self.take(end)
        return False

    def run(self):
        frames = []                     # None for an array, [set of keys, pending key]
        while True:
            self.whitespace()
            byte = self.peek()
            opened = False
            if byte == 0x7B:
                self.i += 1
                if not self.take(0x7D):
                    frames.append([set(), self.object_key()])
                    opened = True
            elif byte == 0x5B:
                self.i += 1
                if not self.take(0x5D):
                    frames.append(None)
                    opened = True
            elif byte == 0x22:
                self.string()
            elif byte in b"ntf":
                self.i += 5 if byte == 0x66 else 4
            else:
                self.number()
            if opened:
                continue
            again = False
            while frames:
                frame = frames[-1]
                if frame is None:
                    again = self.separator(0x5D)
                else:
                    self.whitespace()
                    if frame[1] in frame[0]:
                        raise Refusal("DuplicateField", field=frame[1])
                    frame[0].add(frame[1])
                    again = self.separator(0x7D)
                    if again:
                        frame[1] = self.object_key()
                if again:
                    break
                frames.pop()
            if not again:
                return


def validate_json_at_depth(b, root_depth):
    if root_depth == 0:
        raise Refusal("Message", **{"0": "JSON root depth must be at least 1"})
    walk = Walk(b)
    walk.whitespace()
    Scanner(b, walk.i, root_depth).run()
    walk.run()
    walk.whitespace()
    if walk.i < len(b):
        raise Refusal("TrailingCharacters", **pos_from_offset(b, walk.i))


def check(data, root_depth=1):
    """`from_utf8(data)` and then `validate_json_at_depth(text, root_depth)`."""
    data = bytes(data)
    refusal = utf8_error(data)
    if refusal is not None:
        return refusal
    try:
        validate_json_at_depth(data, root_depth)
    except Refusal as found:
        return found
    return None
