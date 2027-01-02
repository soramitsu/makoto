"""A Python transcription of serde_json 1.0.151's reader for `from_slice`.

Written from the Rust source (the Kasumi fork the Niue services build,
/Users/takemiyamakoto/soramitsudev/kasumi/vendor/serde_json-1.0.151; its
read.rs, de.rs and error.rs are byte-identical to the crates.io 1.0.151) and
from serde_core / serde_derive 1.0.229, independently of the Makoto code. It
is the oracle for error positions and texts. Each method names the Rust
function it transcribes; NOTES.md ("Error positions: the source rules")
quotes the lines the position rules rest on.

Only `SliceRead` (`serde_json::from_slice`) is modelled: that is what
actix-web's `Json` extractor and the services call. Features: `arbitrary` =
`arbitrary_precision` (on in all four services, see NOTES.md "Which wording
is mine"); `float_roundtrip` and `unbounded_depth` are off.

`serde_json.Error` is modelled as `SerdeError(code, line, column, msg)`;
`display()` is its `Display` (error.rs `impl Display for ErrorImpl`).
A data error (`ErrorCode::Message`) starts with line 0 and gets its position
from the first `fix_position` that sees it, exactly as in de.rs.
"""
import math
from decimal import Decimal

# Display text for ErrorCode in error.rs
TEXT = {
    'EofWhileParsingList': 'EOF while parsing a list',
    'EofWhileParsingObject': 'EOF while parsing an object',
    'EofWhileParsingString': 'EOF while parsing a string',
    'EofWhileParsingValue': 'EOF while parsing a value',
    'ExpectedColon': 'expected `:`',
    'ExpectedListCommaOrEnd': 'expected `,` or `]`',
    'ExpectedObjectCommaOrEnd': 'expected `,` or `}`',
    'ExpectedSomeIdent': 'expected ident',
    'ExpectedSomeValue': 'expected value',
    'ExpectedDoubleQuote': 'expected `"`',
    'InvalidEscape': 'invalid escape',
    'InvalidNumber': 'invalid number',
    'NumberOutOfRange': 'number out of range',
    'InvalidUnicodeCodePoint': 'invalid unicode code point',
    'ControlCharacterWhileParsingString':
        'control character (\\u0000-\\u001F) found while parsing a string',
    'KeyMustBeAString': 'key must be a string',
    'ExpectedNumericKey': 'invalid value: expected key to be a number in quotes',
    'FloatKeyMustBeFinite': 'float key must be finite (got NaN or +/-inf)',
    'LoneLeadingSurrogateInHexEscape': 'lone leading surrogate in hex escape',
    'TrailingComma': 'trailing comma',
    'TrailingCharacters': 'trailing characters',
    'UnexpectedEndOfHexEscape': 'unexpected end of hex escape',
    'RecursionLimitExceeded': 'recursion limit exceeded',
}

# The library's serde codes (json_serde::SE_*), in ErrorCode order.
CODES = list(TEXT)
CODE_NUMBER = {name: 32 + k for k, name in enumerate(CODES)}


class SerdeError(Exception):
    def __init__(self, code, line, column, msg=None, index=None):
        super().__init__(code)
        self.code = code          # ErrorCode name, or 'Message'
        self.line = line
        self.column = column
        self.msg = msg
        self.index = index        # the SliceRead index passed to position_of_index

    def text(self):
        return self.msg if self.code == 'Message' else TEXT[self.code]

    def display(self):
        if self.line == 0:
            return self.text()
        return '%s at line %d column %d' % (self.text(), self.line, self.column)

    def __repr__(self):
        return 'SerdeError(%r, %r)' % (self.display(), self.index)


def data_error(msg):
    """de::Error::custom: a Message with no position (line 0)."""
    return SerdeError('Message', 0, 0, msg)


# ---------------------------------------------------------------- messages

def zmij(x):
    """zmij 1.0.23 `Buffer::format` of a finite f64 (lib.rs `write`).

    Digits are the shortest correctly rounded ones (Python repr gives the same
    digits); the layout is zmij's: fixed notation for decimal exponents -5..=15,
    otherwise d[.ddd]e(+|-)E."""
    if x == 0.0:
        return '-0.0' if math.copysign(1.0, x) < 0 else '0.0'
    sign = '-' if x < 0 else ''
    d = Decimal(repr(abs(x)))
    t = d.as_tuple()
    digits = ''.join(map(str, t.digits)).rstrip('0') or '0'
    # value = 0.digits... ; scientific exponent of the first digit
    e = len(t.digits) + t.exponent - 1
    n = len(digits)
    if -5 <= e <= 15:
        if n - 1 <= e:
            return sign + digits + '0' * (e - n + 1) + '.0'
        if e >= 0:
            return sign + digits[:e + 1] + '.' + digits[e + 1:]
        return sign + '0.' + '0' * (-e - 1) + digits
    mant = digits[0] + ('.' + digits[1:] if n > 1 else '')
    return sign + mant + 'e' + ('+' if e >= 0 else '-') + str(abs(e))


def rust_debug_str(s):
    """`format!("{:?}", s)` for ASCII text; None for non-ASCII (the library's
    json_debug covers it against its own transcription of the Unicode tables)."""
    out = ['"']
    for ch in s:
        c = ord(ch)
        if c >= 0x80:
            return None
        if ch == '"':
            out.append('\\"')
        elif ch == '\\':
            out.append('\\\\')
        elif ch == '\n':
            out.append('\\n')
        elif ch == '\t':
            out.append('\\t')
        elif ch == '\r':
            out.append('\\r')
        elif ch == '\0':
            out.append('\\0')
        elif 0x20 <= c <= 0x7e:
            out.append(ch)
        else:
            out.append('\\u{%x}' % c)
    out.append('"')
    return ''.join(out)


class Unexpected:
    """serde::de::Unexpected, displayed through serde_json's JsonUnexpected
    (error.rs 465-479: Unit is "null", Float goes through zmij)."""

    def __init__(self, kind, value=None):
        self.kind = kind
        self.value = value

    def display(self):
        k, v = self.kind, self.value
        if k == 'Bool':
            return 'boolean `%s`' % ('true' if v else 'false')
        if k in ('Unsigned', 'Signed'):
            return 'integer `%d`' % v
        if k == 'Float':
            return 'floating point `%s`' % zmij(v)
        if k == 'Str':
            d = rust_debug_str(v)
            if d is None:
                raise NonAscii()
            return 'string ' + d
        if k == 'Unit':
            return 'null'
        return {
            'Seq': 'sequence', 'Map': 'map', 'UnitVariant': 'unit variant',
            'NewtypeVariant': 'newtype variant', 'TupleVariant': 'tuple variant',
            'StructVariant': 'struct variant', 'Bytes': 'byte array',
            'Option': 'Option value', 'NewtypeStruct': 'newtype struct',
            'Enum': 'enum',
        }.get(k, v if k == 'Other' else k)


class NonAscii(Exception):
    """A message would quote a non-ASCII string with Debug escaping."""


def invalid_type(unexp, exp):
    return data_error('invalid type: %s, expected %s' % (unexp.display(), exp))


def invalid_value(unexp, exp):
    return data_error('invalid value: %s, expected %s' % (unexp.display(), exp))


def one_of(names):
    if len(names) == 1:
        return '`%s`' % names[0]
    if len(names) == 2:
        return '`%s` or `%s`' % (names[0], names[1])
    return 'one of ' + ', '.join('`%s`' % x for x in names)


def unknown_field(field, expected):
    if not expected:
        return data_error('unknown field `%s`, there are no fields' % field)
    return data_error('unknown field `%s`, expected %s' % (field, one_of(expected)))


def unknown_variant(variant, expected):
    if not expected:
        return data_error('unknown variant `%s`, there are no variants' % variant)
    return data_error('unknown variant `%s`, expected %s' % (variant, one_of(expected)))


def missing_field(field):
    return data_error('missing field `%s`' % field)


def duplicate_field(field):
    return data_error('duplicate field `%s`' % field)


def invalid_length(n, exp):
    return data_error('invalid length %d, expected %s' % (n, exp))


# de.rs POW10 (Rust literals are correctly rounded, as is Python's float()).
POW10 = [float('1e%d' % k) for k in range(309)]
U64_MAX = 2**64 - 1
I32_MAX = 2**31 - 1


def overflow(a, b, c):
    """de.rs `overflow!(a * 10 + b, c)`."""
    return a >= c // 10 and (a > c // 10 or b > c % 10)


def wrapping_abs_i32(e):
    if e == -2**31:
        return e
    return abs(e)


class Num:
    """de.rs ParserNumber."""

    def __init__(self, kind, value):
        self.kind = kind      # 'F64' | 'U64' | 'I64' | 'String'
        self.value = value

    def unexpected(self):
        """ParserNumber::invalid_type's Unexpected."""
        if self.kind == 'F64':
            return Unexpected('Float', self.value)
        if self.kind == 'U64':
            return Unexpected('Unsigned', self.value)
        if self.kind == 'I64':
            return Unexpected('Signed', self.value)
        return Unexpected('Other', 'number')


# ---------------------------------------------------------------- the reader

class De:
    def __init__(self, data, arbitrary=True):
        self.s = bytes(data)
        self.n = len(self.s)
        self.i = 0
        self.remaining_depth = 128
        self.arbitrary = arbitrary

    # ---- read.rs SliceRead
    def position_of_index(self, i):
        start = self.s.rfind(b'\n', 0, i) + 1
        return 1 + self.s.count(b'\n', 0, start), i - start

    def at(self, code, i):
        line, col = self.position_of_index(i)
        return SerdeError(code, line, col, index=i)

    def error(self, code):            # de.rs `error` and read.rs `error`: position()
        return self.at(code, self.i)

    def peek_error(self, code):       # peek_position(): min(len, index + 1)
        return self.at(code, min(self.n, self.i + 1))

    def next(self):
        if self.i < self.n:
            b = self.s[self.i]
            self.i += 1
            return b
        return None

    def peek(self):
        return self.s[self.i] if self.i < self.n else None

    def discard(self):
        self.i += 1

    def peek_or_null(self):
        b = self.peek()
        return 0 if b is None else b

    def next_or_null(self):
        b = self.next()
        return 0 if b is None else b

    @staticmethod
    def is_escape(b, ctrl):
        return b == 0x22 or b == 0x5c or (ctrl and b < 0x20)

    def parse_str_bytes(self, validate):
        """read.rs SliceRead::parse_str_bytes (+ as_str when validate)."""
        start = self.i
        scratch = bytearray()
        copied = False
        while True:
            while self.i < self.n and not self.is_escape(self.s[self.i], validate):
                self.i += 1
            if self.i == self.n:
                raise self.error('EofWhileParsingString')
            b = self.s[self.i]
            if b == 0x22:
                if copied:
                    scratch += self.s[start:self.i]
                    out = bytes(scratch)
                else:
                    out = self.s[start:self.i]
                self.i += 1
                if validate:
                    try:
                        return out.decode('utf-8')
                    except UnicodeDecodeError:
                        raise self.error('InvalidUnicodeCodePoint')
                return out
            if b == 0x5c:
                scratch += self.s[start:self.i]
                copied = True
                self.i += 1
                self.parse_escape(validate, scratch)
                start = self.i
            else:
                self.i += 1
                raise self.error('ControlCharacterWhileParsingString')

    def parse_str(self):
        return self.parse_str_bytes(True)

    def ignore_str(self):
        """read.rs SliceRead::ignore_str: no UTF-8 or surrogate check, and the
        control-character error is raised before the index moves."""
        while True:
            while self.i < self.n and not self.is_escape(self.s[self.i], True):
                self.i += 1
            if self.i == self.n:
                raise self.error('EofWhileParsingString')
            b = self.s[self.i]
            if b == 0x22:
                self.i += 1
                return
            if b == 0x5c:
                self.i += 1
                self.ignore_escape()
            else:
                raise self.error('ControlCharacterWhileParsingString')

    def decode_hex_escape(self):
        """read.rs SliceRead::decode_hex_escape."""
        if self.n - self.i >= 4:
            q = self.s[self.i:self.i + 4]
            self.i += 4
            try:
                if not all(chr(c) in '0123456789abcdefABCDEF' for c in q):
                    raise ValueError
                return int(q.decode('ascii'), 16)
            except ValueError:
                raise self.error('InvalidEscape')
        self.i = self.n
        raise self.error('EofWhileParsingString')

    def next_or_eof(self):
        b = self.next()
        if b is None:
            raise self.error('EofWhileParsingString')
        return b

    def peek_or_eof(self):
        b = self.peek()
        if b is None:
            raise self.error('EofWhileParsingString')
        return b

    def parse_escape(self, validate, scratch):
        ch = self.next_or_eof()
        simple = {0x22: b'"', 0x5c: b'\\', 0x2f: b'/', 0x62: b'\x08', 0x66: b'\x0c',
                  0x6e: b'\n', 0x72: b'\r', 0x74: b'\t'}
        if ch in simple:
            scratch += simple[ch]
        elif ch == 0x75:
            self.parse_unicode_escape(validate, scratch)
        else:
            raise self.error('InvalidEscape')

    @staticmethod
    def push_wtf8(n, scratch):
        if n < 0x80:
            scratch.append(n)
        elif n < 0x800:
            scratch += bytes([0xc0 | (n >> 6), 0x80 | (n & 63)])
        elif n < 0x10000:
            scratch += bytes([0xe0 | (n >> 12), 0x80 | ((n >> 6) & 63), 0x80 | (n & 63)])
        else:
            scratch += bytes([0xf0 | (n >> 18), 0x80 | ((n >> 12) & 63),
                              0x80 | ((n >> 6) & 63), 0x80 | (n & 63)])

    def parse_unicode_escape(self, validate, scratch):
        n = self.decode_hex_escape()
        if validate and 0xDC00 <= n <= 0xDFFF:
            raise self.error('LoneLeadingSurrogateInHexEscape')
        while True:
            if n < 0xD800 or n > 0xDBFF:
                self.push_wtf8(n, scratch)
                return
            n1 = n
            if self.peek_or_eof() == 0x5c:
                self.discard()
            else:
                if validate:
                    self.discard()
                    raise self.error('UnexpectedEndOfHexEscape')
                self.push_wtf8(n1, scratch)
                return
            if self.peek_or_eof() == 0x75:
                self.discard()
            else:
                if validate:
                    self.discard()
                    raise self.error('UnexpectedEndOfHexEscape')
                self.push_wtf8(n1, scratch)
                self.parse_escape(validate, scratch)
                return
            n2 = self.decode_hex_escape()
            if n2 < 0xDC00 or n2 > 0xDFFF:
                if validate:
                    raise self.error('LoneLeadingSurrogateInHexEscape')
                self.push_wtf8(n1, scratch)
                n = n2
                continue
            self.push_wtf8((((n1 - 0xD800) << 10) | (n2 - 0xDC00)) + 0x10000, scratch)
            return

    def ignore_escape(self):
        ch = self.next_or_eof()
        if ch in b'"\\/bfnrt':
            return
        if ch == 0x75:
            self.decode_hex_escape()
            return
        raise self.error('InvalidEscape')

    # ---- de.rs Deserializer
    def fix_position(self, err):
        """Error::fix_position(|code| self.error(code)): only a line-0 error moves."""
        if err.line == 0:
            line, col = self.position_of_index(self.i)
            return SerdeError(err.code, line, col, err.msg, index=self.i)
        return err

    def parse_whitespace(self):
        while True:
            b = self.peek()
            if b in (0x20, 0x0a, 0x09, 0x0d):
                self.discard()
            else:
                return b

    def end(self):
        if self.parse_whitespace() is not None:
            raise self.peek_error('TrailingCharacters')

    def parse_ident(self, ident):
        for expected in ident:
            b = self.next()
            if b is None:
                raise self.error('EofWhileParsingValue')
            if b != expected:
                raise self.error('ExpectedSomeIdent')

    def peek_invalid_type(self, exp):
        """de.rs peek_invalid_type: returns the error (never raises)."""
        try:
            b = self.peek_or_null()
            if b == 0x6e:
                self.discard()
                self.parse_ident(b'ull')
                err = invalid_type(Unexpected('Unit'), exp)
            elif b == 0x74:
                self.discard()
                self.parse_ident(b'rue')
                err = invalid_type(Unexpected('Bool', True), exp)
            elif b == 0x66:
                self.discard()
                self.parse_ident(b'alse')
                err = invalid_type(Unexpected('Bool', False), exp)
            elif b == 0x2d:
                self.discard()
                err = invalid_type(self.parse_any_number(False).unexpected(), exp)
            elif 0x30 <= b <= 0x39:
                err = invalid_type(self.parse_any_number(True).unexpected(), exp)
            elif b == 0x22:
                self.discard()
                s = self.parse_str()
                err = invalid_type(Unexpected('Str', s), exp)
            elif b == 0x5b:
                err = invalid_type(Unexpected('Seq'), exp)
            elif b == 0x7b:
                err = invalid_type(Unexpected('Map'), exp)
            else:
                err = self.peek_error('ExpectedSomeValue')
        except SerdeError as e:
            return e
        return self.fix_position(err)

    def parse_integer(self, positive):
        b = self.next()
        if b is None:
            raise self.error('EofWhileParsingValue')
        if b == 0x30:
            if 0x30 <= self.peek_or_null() <= 0x39:
                raise self.peek_error('InvalidNumber')
            return self.parse_number(positive, 0)
        if 0x31 <= b <= 0x39:
            sig = b - 0x30
            while True:
                c = self.peek_or_null()
                if 0x30 <= c <= 0x39:
                    d = c - 0x30
                    if overflow(sig, d, U64_MAX):
                        return Num('F64', self.parse_long_integer(positive, sig))
                    self.discard()
                    sig = sig * 10 + d
                else:
                    return self.parse_number(positive, sig)
        raise self.error('InvalidNumber')

    def parse_number(self, positive, sig):
        c = self.peek_or_null()
        if c == 0x2e:
            return Num('F64', self.parse_decimal(positive, sig, 0))
        if c in (0x65, 0x45):
            return Num('F64', self.parse_exponent(positive, sig, 0))
        if positive:
            return Num('U64', sig)
        neg = (-sig) & U64_MAX               # (significand as i64).wrapping_neg()
        neg = neg - 2**64 if neg >= 2**63 else neg
        if neg >= 0:
            return Num('F64', -float(sig))   # also `-0` -> -0.0
        return Num('I64', neg)

    def parse_decimal(self, positive, sig, exp_before):
        self.discard()
        exp_after = 0
        while True:
            c = self.peek_or_null()
            if not (0x30 <= c <= 0x39):
                break
            d = c - 0x30
            if overflow(sig, d, U64_MAX):
                return self.parse_decimal_overflow(positive, sig, exp_before + exp_after)
            self.discard()
            sig = sig * 10 + d
            exp_after -= 1
        if exp_after == 0:
            if self.peek() is not None:
                raise self.peek_error('InvalidNumber')
            raise self.peek_error('EofWhileParsingValue')
        exponent = exp_before + exp_after
        if self.peek_or_null() in (0x65, 0x45):
            return self.parse_exponent(positive, sig, exponent)
        return self.f64_from_parts(positive, sig, exponent)

    def parse_exponent(self, positive, sig, starting_exp):
        self.discard()
        c = self.peek_or_null()
        positive_exp = True
        if c == 0x2b:
            self.discard()
        elif c == 0x2d:
            self.discard()
            positive_exp = False
        b = self.next()
        if b is None:
            raise self.error('EofWhileParsingValue')
        if not (0x30 <= b <= 0x39):
            raise self.error('InvalidNumber')
        exp = b - 0x30
        while True:
            c = self.peek_or_null()
            if not (0x30 <= c <= 0x39):
                break
            self.discard()
            d = c - 0x30
            if overflow(exp, d, I32_MAX):
                return self.parse_exponent_overflow(positive, sig == 0, positive_exp)
            exp = exp * 10 + d
        if positive_exp:
            final = min(I32_MAX, starting_exp + exp)          # saturating_add
        else:
            final = max(-2**31, starting_exp - exp)           # saturating_sub
        return self.f64_from_parts(positive, sig, final)

    def f64_from_parts(self, positive, sig, exponent):
        f = float(sig)
        while True:
            k = wrapping_abs_i32(exponent)
            if 0 <= k < len(POW10):
                if exponent >= 0:
                    f = f * POW10[k]
                    if math.isinf(f):
                        raise self.error('NumberOutOfRange')
                else:
                    f = f / POW10[k]
                break
            if f == 0.0:
                break
            if exponent >= 0:
                raise self.error('NumberOutOfRange')
            f = f / 1e308
            exponent += 308
        return f if positive else -f

    def parse_long_integer(self, positive, sig):
        exponent = 0
        while True:
            c = self.peek_or_null()
            if 0x30 <= c <= 0x39:
                self.discard()
                exponent += 1
            elif c == 0x2e:
                return self.parse_decimal(positive, sig, exponent)
            elif c in (0x65, 0x45):
                return self.parse_exponent(positive, sig, exponent)
            else:
                return self.f64_from_parts(positive, sig, exponent)

    def parse_decimal_overflow(self, positive, sig, exponent):
        while 0x30 <= self.peek_or_null() <= 0x39:
            self.discard()
        if self.peek_or_null() in (0x65, 0x45):
            return self.parse_exponent(positive, sig, exponent)
        return self.f64_from_parts(positive, sig, exponent)

    def parse_exponent_overflow(self, positive, zero_sig, positive_exp):
        if not zero_sig and positive_exp:
            raise self.error('NumberOutOfRange')
        while 0x30 <= self.peek_or_null() <= 0x39:
            self.discard()
        return 0.0 if positive else -0.0

    def parse_any_number(self, positive):
        if not self.arbitrary:
            return self.parse_integer(positive)
        buf = [] if positive else ['-']
        self.scan_integer(buf)
        text = ''.join(buf)
        if positive:
            v = int(text) if '.' not in text and 'e' not in text else None
            if v is not None and v <= U64_MAX:
                return Num('U64', v)
        else:
            v = int(text) if '.' not in text and 'e' not in text else None
            if v is not None and -2**63 <= v <= 2**63 - 1:
                return Num('I64', v)
        return Num('String', text)

    def scan_or_eof(self, buf):
        b = self.next()
        if b is None:
            raise self.error('EofWhileParsingValue')
        buf.append(chr(b))
        return b

    def scan_integer(self, buf):
        b = self.scan_or_eof(buf)
        if b == 0x30:
            if 0x30 <= self.peek_or_null() <= 0x39:
                raise self.peek_error('InvalidNumber')
            return self.scan_number(buf)
        if 0x31 <= b <= 0x39:
            while True:
                c = self.peek_or_null()
                if 0x30 <= c <= 0x39:
                    self.discard()
                    buf.append(chr(c))
                else:
                    return self.scan_number(buf)
        raise self.error('InvalidNumber')

    def scan_number(self, buf):
        c = self.peek_or_null()
        if c == 0x2e:
            return self.scan_decimal(buf)
        if c in (0x65, 0x45):
            return self.scan_exponent(buf)

    def scan_decimal(self, buf):
        self.discard()
        buf.append('.')
        one = False
        while 0x30 <= self.peek_or_null() <= 0x39:
            buf.append(chr(self.peek()))
            self.discard()
            one = True
        if not one:
            if self.peek() is not None:
                raise self.peek_error('InvalidNumber')
            raise self.peek_error('EofWhileParsingValue')
        if self.peek_or_null() in (0x65, 0x45):
            self.scan_exponent(buf)

    def scan_exponent(self, buf):
        self.discard()
        buf.append('e')
        c = self.peek_or_null()
        if c == 0x2b:
            self.discard()
            buf.append('+')
        elif c == 0x2d:
            self.discard()
            buf.append('-')
        else:
            buf.append('+')
        b = self.scan_or_eof(buf)
        if not (0x30 <= b <= 0x39):
            raise self.error('InvalidNumber')
        while 0x30 <= self.peek_or_null() <= 0x39:
            buf.append(chr(self.peek()))
            self.discard()

    def parse_object_colon(self):
        b = self.parse_whitespace()
        if b == 0x3a:
            self.discard()
            return
        if b is None:
            raise self.peek_error('EofWhileParsingObject')
        raise self.peek_error('ExpectedColon')

    def end_seq(self):
        """Returns an error or None (it is always called, also after a failed visit)."""
        b = self.parse_whitespace()
        if b == 0x5d:
            self.discard()
            return None
        if b == 0x2c:
            self.discard()
            if self.parse_whitespace() == 0x5d:
                return self.peek_error('TrailingComma')
            return self.peek_error('TrailingCharacters')
        if b is None:
            return self.peek_error('EofWhileParsingList')
        return self.peek_error('TrailingCharacters')

    def end_map(self):
        b = self.parse_whitespace()
        if b == 0x7d:
            self.discard()
            return None
        if b == 0x2c:
            return self.peek_error('TrailingComma')
        if b is None:
            return self.peek_error('EofWhileParsingObject')
        return self.peek_error('TrailingCharacters')

    def ignore_value(self):
        stack = []
        enclosing = None
        while True:
            b = self.parse_whitespace()
            if b is None:
                raise self.peek_error('EofWhileParsingValue')
            frame = None
            if b == 0x6e:
                self.discard()
                self.parse_ident(b'ull')
            elif b == 0x74:
                self.discard()
                self.parse_ident(b'rue')
            elif b == 0x66:
                self.discard()
                self.parse_ident(b'alse')
            elif b == 0x2d:
                self.discard()
                self.ignore_integer()
            elif 0x30 <= b <= 0x39:
                self.ignore_integer()
            elif b == 0x22:
                self.discard()
                self.ignore_str()
            elif b in (0x5b, 0x7b):
                if enclosing is not None:
                    stack.append(enclosing)
                    enclosing = None
                self.discard()
                frame = b
            else:
                raise self.peek_error('ExpectedSomeValue')
            if frame is not None:
                accept_comma = False
            else:
                if enclosing is not None:
                    frame = enclosing
                    enclosing = None
                    accept_comma = True
                elif stack:
                    frame = stack.pop()
                    accept_comma = True
                else:
                    return
            while True:
                c = self.parse_whitespace()
                if c == 0x2c and accept_comma:
                    self.discard()
                    break
                if (c == 0x5d and frame == 0x5b) or (c == 0x7d and frame == 0x7b):
                    pass
                elif c is not None:
                    if accept_comma:
                        raise self.peek_error('ExpectedListCommaOrEnd' if frame == 0x5b
                                              else 'ExpectedObjectCommaOrEnd')
                    break
                else:
                    raise self.peek_error('EofWhileParsingList' if frame == 0x5b
                                          else 'EofWhileParsingObject')
                self.discard()
                if not stack:
                    return
                frame = stack.pop()
                accept_comma = True
            if frame == 0x7b:
                c = self.parse_whitespace()
                if c == 0x22:
                    self.discard()
                elif c is None:
                    raise self.peek_error('EofWhileParsingObject')
                else:
                    raise self.peek_error('KeyMustBeAString')
                self.ignore_str()
                c = self.parse_whitespace()
                if c == 0x3a:
                    self.discard()
                elif c is None:
                    raise self.peek_error('EofWhileParsingObject')
                else:
                    raise self.peek_error('ExpectedColon')
            enclosing = frame

    def ignore_integer(self):
        b = self.next_or_null()
        if b == 0x30:
            if 0x30 <= self.peek_or_null() <= 0x39:
                raise self.peek_error('InvalidNumber')
        elif 0x31 <= b <= 0x39:
            while 0x30 <= self.peek_or_null() <= 0x39:
                self.discard()
        else:
            raise self.error('InvalidNumber')
        c = self.peek_or_null()
        if c == 0x2e:
            self.ignore_decimal()
        elif c in (0x65, 0x45):
            self.ignore_exponent()

    def ignore_decimal(self):
        self.discard()
        one = False
        while 0x30 <= self.peek_or_null() <= 0x39:
            self.discard()
            one = True
        if not one:
            raise self.peek_error('InvalidNumber')
        if self.peek_or_null() in (0x65, 0x45):
            self.ignore_exponent()

    def ignore_exponent(self):
        self.discard()
        if self.peek_or_null() in (0x2b, 0x2d):
            self.discard()
        b = self.next_or_null()
        if not (0x30 <= b <= 0x39):
            raise self.error('InvalidNumber')
        while 0x30 <= self.peek_or_null() <= 0x39:
            self.discard()

    def check_recursion_enter(self):
        self.remaining_depth -= 1
        if self.remaining_depth == 0:
            raise self.peek_error('RecursionLimitExceeded')

    def scan_integer128(self):
        b = self.next_or_null()
        if b == 0x30:
            if 0x30 <= self.peek_or_null() <= 0x39:
                raise self.peek_error('InvalidNumber')
            return '0'
        if 0x31 <= b <= 0x39:
            buf = [chr(b)]
            while 0x30 <= self.peek_or_null() <= 0x39:
                buf.append(chr(self.peek()))
                self.discard()
            return ''.join(buf)
        raise self.error('InvalidNumber')


# ---------------------------------------------------------------- types
#
# A type is a tuple:
#   ('unit',) ('bool',) ('char',) ('string',) ('f64',)
#   ('int', 'u8'|'u16'|'u32'|'u64'|'usize'|'i8'|'i16'|'i32'|'i64'|'isize')
#   ('u128',) ('i128',)
#   ('option', T) ('vec', T) ('map', K, V)
#   ('struct', Name, [field...], deny_unknown, expecting_prefix)
#        field = (name, T, default) with default in (False, True)
#   ('enum', Name, [variant...], deny_unknown)
#        variant = (name, 'unit') | (name, 'newtype', T) | (name, 'tuple', [T])
#                  | (name, 'struct', [field...])
#   ('value',) ('ignored',) ('raw',)

INT_RANGE = {
    'u8': (0, 2**8 - 1), 'u16': (0, 2**16 - 1), 'u32': (0, 2**32 - 1),
    'u64': (0, 2**64 - 1), 'usize': (0, 2**64 - 1),
    'i8': (-2**7, 2**7 - 1), 'i16': (-2**15, 2**15 - 1), 'i32': (-2**31, 2**31 - 1),
    'i64': (-2**63, 2**63 - 1), 'isize': (-2**63, 2**63 - 1),
}


def expecting(ty):
    k = ty[0]
    if k == 'unit':
        return 'unit'
    if k == 'bool':
        return 'a boolean'
    if k == 'char':
        return 'a character'
    if k == 'string':
        return 'a string'
    if k == 'f64':
        return 'f64'
    if k == 'int':
        return ty[1]
    if k in ('u128', 'i128'):
        return k
    if k == 'option':
        return 'option'
    if k == 'vec':
        return 'a sequence'
    if k == 'map':
        return 'a map'
    if k == 'struct':
        return ty[4] if len(ty) > 4 else 'struct ' + ty[1]
    if k == 'enum':
        return 'enum ' + ty[1]
    if k in ('value', 'raw'):
        return 'any valid JSON value'
    if k == 'ignored':
        return 'anything at all'
    if k == 'tuple_variant':
        return ty[1]
    raise ValueError(ty)


def visit_number(num, ty):
    """The primitive visitors of serde_core impls.rs (impl_deserialize_num)."""
    exp = expecting(ty)
    if ty[0] == 'f64':
        return
    if ty[0] == 'int':
        lo, hi = INT_RANGE[ty[1]]
        if num.kind == 'F64':
            raise invalid_type(Unexpected('Float', num.value), exp)
        if num.kind == 'U64':
            if num.value > hi:
                raise invalid_value(Unexpected('Unsigned', num.value), exp)
            return
        if num.kind == 'I64':
            if num.value < lo or num.value > hi:
                raise invalid_value(Unexpected('Signed', num.value), exp)
            return
    if ty[0] == 'char':
        raise invalid_type(num.unexpected(), exp)
    raise invalid_type(num.unexpected(), exp)


def deserialize_number(de, ty):
    """de.rs deserialize_number (typed integers and f64)."""
    b = de.parse_whitespace()
    if b is None:
        raise de.peek_error('EofWhileParsingValue')
    try:
        if b == 0x2d:
            de.discard()
            num = de.parse_integer(False)
        elif 0x30 <= b <= 0x39:
            num = de.parse_integer(True)
        else:
            raise de.peek_invalid_type(expecting(ty))
        visit_number(num, ty)
        return num
    except SerdeError as e:
        raise de.fix_position(e)


def deserialize(de, ty):
    k = ty[0]
    if k in ('int', 'f64'):
        return deserialize_number(de, ty)
    if k == 'u128':
        b = de.parse_whitespace()
        if b == 0x2d:
            raise de.peek_error('NumberOutOfRange')
        if b is None:
            raise de.peek_error('EofWhileParsingValue')
        text = de.scan_integer128()
        if int(text) > 2**128 - 1:
            raise de.error('NumberOutOfRange')
        return int(text)
    if k == 'i128':
        b = de.parse_whitespace()
        neg = False
        if b == 0x2d:
            de.discard()
            neg = True
        elif b is None:
            raise de.peek_error('EofWhileParsingValue')
        text = de.scan_integer128()
        v = -int(text) if neg else int(text)
        if not (-2**127 <= v <= 2**127 - 1):
            raise de.error('NumberOutOfRange')
        return v
    if k == 'bool':
        return with_peek(de, ty, {0x74: (b'rue', True), 0x66: (b'alse', False)})
    if k == 'unit':
        return with_peek(de, ty, {0x6e: (b'ull', None)})
    if k in ('string', 'char'):
        return deserialize_str(de, ty)
    if k == 'option':
        b = de.parse_whitespace()
        if b == 0x6e:
            de.discard()
            de.parse_ident(b'ull')
            return None
        return deserialize(de, ty[1])
    if k == 'vec':
        return deserialize_seq(de, ty, visit_vec)
    if k == 'map':
        return deserialize_container(de, ty, None, visit_btreemap, '{')
    if k == 'struct':
        return deserialize_container(de, ty, visit_struct_seq, visit_struct_map, '[{')
    if k == 'enum':
        return deserialize_enum(de, ty)
    if k == 'value':
        return deserialize_any(de)
    if k == 'ignored':
        de.ignore_value()
        return None
    if k == 'raw':
        de.parse_whitespace()
        start = de.i
        de.ignore_value()
        try:
            return de.s[start:de.i].decode('utf-8')
        except UnicodeDecodeError:
            raise de.error('InvalidUnicodeCodePoint')
    raise ValueError(ty)


def with_peek(de, ty, table):
    """deserialize_bool / deserialize_unit."""
    b = de.parse_whitespace()
    if b is None:
        raise de.peek_error('EofWhileParsingValue')
    try:
        if b in table:
            de.discard()
            de.parse_ident(table[b][0])
            return table[b][1]
        raise de.peek_invalid_type(expecting(ty))
    except SerdeError as e:
        raise de.fix_position(e)


def deserialize_str(de, ty):
    b = de.parse_whitespace()
    if b is None:
        raise de.peek_error('EofWhileParsingValue')
    try:
        if b == 0x22:
            de.discard()
            s = de.parse_str()
            if ty[0] == 'char' and len(s) != 1:
                raise invalid_value(Unexpected('Str', s), 'a character')
            return s
        raise de.peek_invalid_type(expecting(ty))
    except SerdeError as e:
        raise de.fix_position(e)


def run_container(de, visit, close):
    """check_recursion! { eat; visit } then (ret, end_seq/end_map)."""
    de.check_recursion_enter()
    de.discard()
    err = None
    try:
        ret = visit()
    except SerdeError as e:
        err = e
        ret = None
    de.remaining_depth += 1
    end_err = de.end_seq() if close == ']' else de.end_map()
    if err is not None:
        raise err
    if end_err is not None:
        raise end_err
    return ret


def deserialize_seq(de, ty, visit):
    b = de.parse_whitespace()
    if b is None:
        raise de.peek_error('EofWhileParsingValue')
    try:
        if b == 0x5b:
            return run_container(de, lambda: visit(de, ty), ']')
        raise de.peek_invalid_type(expecting(ty))
    except SerdeError as e:
        raise de.fix_position(e)


def deserialize_container(de, ty, visit_seq, visit_map, allowed):
    """deserialize_map ('{' only) / deserialize_struct ('[' and '{')."""
    b = de.parse_whitespace()
    if b is None:
        raise de.peek_error('EofWhileParsingValue')
    try:
        if b == 0x5b and '[' in allowed:
            return run_container(de, lambda: visit_seq(de, ty), ']')
        if b == 0x7b:
            return run_container(de, lambda: visit_map(de, ty), '}')
        raise de.peek_invalid_type(expecting(ty))
    except SerdeError as e:
        raise de.fix_position(e)


class Seq:
    """de.rs SeqAccess."""

    def __init__(self, de):
        self.de = de
        self.first = True

    def has_next(self):
        de = self.de
        b = de.parse_whitespace()
        if b is None:
            raise de.peek_error('EofWhileParsingList')
        if b == 0x5d:
            return False
        if self.first:
            self.first = False
            return True
        if b == 0x2c:
            de.discard()
            c = de.parse_whitespace()
            if c == 0x5d:
                raise de.peek_error('TrailingComma')
            if c is None:
                raise de.peek_error('EofWhileParsingValue')
            return True
        raise de.peek_error('ExpectedListCommaOrEnd')


class Map:
    """de.rs MapAccess."""

    def __init__(self, de):
        self.de = de
        self.first = True

    def has_next_key(self):
        de = self.de
        b = de.parse_whitespace()
        if b is None:
            raise de.peek_error('EofWhileParsingObject')
        if b == 0x7d:
            return False
        if self.first:
            self.first = False
            if b == 0x22:
                return True
            raise de.peek_error('KeyMustBeAString')
        if b == 0x2c:
            de.discard()
            c = de.parse_whitespace()
            if c == 0x22:
                return True
            if c == 0x7d:
                raise de.peek_error('TrailingComma')
            if c is None:
                raise de.peek_error('EofWhileParsingValue')
            raise de.peek_error('KeyMustBeAString')
        raise de.peek_error('ExpectedObjectCommaOrEnd')

    def key_str(self):
        """MapKey::deserialize_any (string keys, identifiers)."""
        self.de.discard()
        return self.de.parse_str()

    def key_int(self, kty):
        """MapKey numeric keys (deserialize_numeric_key!)."""
        de = self.de
        de.discard()
        b = de.peek()
        if b is None or not (0x30 <= b <= 0x39 or b == 0x2d):
            raise de.error('ExpectedNumericKey')
        v = deserialize(de, kty)
        if de.peek() == 0x22:
            de.discard()
        else:
            raise de.peek_error('ExpectedDoubleQuote')
        return v

    def value(self, ty):
        self.de.parse_object_colon()
        return deserialize(self.de, ty)


def visit_vec(de, ty):
    seq = Seq(de)
    out = []
    while seq.has_next():
        out.append(deserialize(de, ty[1]))
    return out


def visit_btreemap(de, ty):
    m = Map(de)
    out = {}
    while m.has_next_key():
        k = m.key_str() if ty[1][0] == 'string' else m.key_int(ty[1])
        out[k] = m.value(ty[2])
    return out


def field_names(fields):
    return [f[0] for f in fields]


def visit_struct_map(de, ty, fields=None, deny=None):
    """serde_derive's visit_map for a struct with named fields."""
    if fields is None:
        fields, deny = ty[2], ty[3]
    names = field_names(fields)
    m = Map(de)
    got = {}
    while m.has_next_key():
        key = m.key_str()
        if key in names:
            if key in got:
                raise duplicate_field(key)
            got[key] = m.value(fields[names.index(key)][1])
        else:
            if deny:
                raise unknown_field(key, names)
            m.value(('ignored',))
    for name, fty, default in fields:
        if name not in got and not default:
            if fty[0] == 'option':
                got[name] = None
            else:
                raise missing_field(name)
    return got


def visit_struct_seq(de, ty, fields=None, exp=None):
    """serde_derive's visit_seq for a struct (structs accept JSON arrays)."""
    if fields is None:
        fields = ty[2]
        exp = expecting(ty)
    n = len(fields)
    exp_len = '%s with %d element%s' % (exp, n, '' if n == 1 else 's')
    seq = Seq(de)
    out = {}
    for i, (name, fty, default) in enumerate(fields):
        if seq.has_next():
            out[name] = deserialize(de, fty)
        elif default:
            out[name] = None
        else:
            raise invalid_length(i, exp_len)
    return out


def deserialize_enum(de, ty):
    """de.rs deserialize_enum with serde_derive's externally tagged visitor."""
    name, variants = ty[1], ty[2]
    vnames = [v[0] for v in variants]
    b = de.parse_whitespace()
    if b == 0x7b:
        de.check_recursion_enter()
        de.discard()
        try:
            ret = visit_enum_object(de, ty, vnames)
        finally:
            de.remaining_depth += 1
        c = de.parse_whitespace()
        if c == 0x7d:
            de.discard()
            return ret
        if c is None:
            raise de.error('EofWhileParsingObject')
        raise de.error('ExpectedSomeValue')
    if b == 0x22:
        # UnitVariantAccess: the identifier through deserialize_str.
        try:
            de.discard()
            s = de.parse_str()
            if s not in vnames:
                raise unknown_variant(s, vnames)
        except SerdeError as e:
            raise de.fix_position(e)
        v = variants[vnames.index(s)]
        kind = v[1]
        if kind == 'unit':
            return s
        raise invalid_type(Unexpected('UnitVariant'), kind + ' variant')
    if b is None:
        raise de.peek_error('EofWhileParsingValue')
    raise de.peek_error('ExpectedSomeValue')


def visit_enum_object(de, ty, vnames):
    """VariantAccess::variant_seed and the variant's content."""
    name, variants = ty[1], ty[2]
    b = de.parse_whitespace()
    if b == 0x7d:
        raise de.peek_error('ExpectedSomeValue')
    if b is None:
        raise de.peek_error('EofWhileParsingObject')
    if b != 0x22:
        raise de.peek_error('KeyMustBeAString')
    try:
        de.discard()
        s = de.parse_str()
        if s not in vnames:
            raise unknown_variant(s, vnames)
    except SerdeError as e:
        raise de.fix_position(e)
    de.parse_object_colon()
    v = variants[vnames.index(s)]
    kind = v[1]
    if kind == 'unit':
        return deserialize(de, ('unit',))
    if kind == 'newtype':
        return deserialize(de, v[2])
    if kind == 'tuple':
        exp = 'tuple variant %s::%s' % (name, s)
        fields = [(str(i), t, False) for i, t in enumerate(v[2])]
        return deserialize_seq(de, ('tuple_variant', exp),
                               lambda d, t: visit_struct_seq(d, None, fields, exp))
    if kind == 'struct':
        exp = 'struct variant %s::%s' % (name, s)
        fields = v[2]
        st = ('struct', '', fields, ty[3], exp)
        return deserialize_container(
            de, st,
            lambda d, t: visit_struct_seq(d, None, fields, exp),
            lambda d, t: visit_struct_map(d, None, fields, ty[3]), '[{')
    raise ValueError(v)


def deserialize_any(de):
    """de.rs deserialize_any with serde_json's ValueVisitor (Value)."""
    b = de.parse_whitespace()
    if b is None:
        raise de.peek_error('EofWhileParsingValue')
    if b == 0x6e:
        de.discard()
        de.parse_ident(b'ull')
        return None
    if b == 0x74:
        de.discard()
        de.parse_ident(b'rue')
        return True
    if b == 0x66:
        de.discard()
        de.parse_ident(b'alse')
        return False
    if b == 0x2d:
        de.discard()
        return de.parse_any_number(False)
    if 0x30 <= b <= 0x39:
        return de.parse_any_number(True)
    if b == 0x22:
        de.discard()
        return de.parse_str()
    if b == 0x5b:
        def items():
            seq = Seq(de)
            out = []
            while seq.has_next():
                out.append(deserialize_any(de))
            return out
        return run_container(de, items, ']')
    if b == 0x7b:
        def members():
            m = Map(de)
            out = []
            while m.has_next_key():
                k = m.key_str()
                de.parse_object_colon()
                out.append((k, deserialize_any(de)))
            return out
        return run_container(de, members, '}')
    raise de.peek_error('ExpectedSomeValue')


def from_slice(data, ty, arbitrary=True):
    """serde_json::from_slice::<T>: Ok(value) or the SerdeError."""
    de = De(data, arbitrary)
    value = deserialize(de, ty)
    de.end()
    return value


def result(data, ty, arbitrary=True):
    """('ok', None) or ('err', SerdeError)."""
    try:
        from_slice(data, ty, arbitrary)
        return ('ok', None)
    except SerdeError as e:
        return ('err', e)
