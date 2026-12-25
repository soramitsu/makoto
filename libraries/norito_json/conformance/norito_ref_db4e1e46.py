"""Independent reference for Norito's strict JSON validator.

A transliteration, written from the Rust source at Iroha
db4e1e461d8eb75c1c3254fb69379a3214be5a95 (`crates/norito/src/lib.rs`
`validate_json_at_depth`, `Parser::skip_value_at_depth`, `skip_string_bounded`,
`read_unicode_escape`, `parse_string`, `parse_bool`, `parse_null`,
`parse_number_value`; `crates/norito/src/json/preflight.rs` `Scanner`), of the
decision and of the first error (Rust variant and its `byte` field).  The Rust
was not run.  Nothing here shares code with the Makoto library: the walk keeps
a Python `set` of decoded keys per object, as the Rust keeps a `BTreeSet`, and
the float overflow rule is decided with exact rational arithmetic (cross-checked
against CPython's correctly rounded `float()`), not with the digit table the
Makoto code uses.

`decide(data, root_depth)` takes bytes.  The Rust takes `&str`; for bytes that
are not UTF-8 this reference answers ("utf8", valid_up_to), which is the
Makoto library's own kind (no Rust caller can reach the validator with them).
"""

from fractions import Fraction

MAX_VALUE_NESTING_DEPTH = 32                     # core.rs:145
MAX_JSON_VALUE_NESTING_DEPTH = MAX_VALUE_NESTING_DEPTH + 1   # lib.rs:657
WS = (0x20, 0x0A, 0x0D, 0x09)                    # preflight.rs:488, lib.rs:3956

# f64: the smallest decimal value that rounds to infinity under
# round-to-nearest-even (the midpoint between f64::MAX and 2^1024).
F64_INF_THRESHOLD = 2 ** 1024 - 2 ** 970
U128_MAX = 2 ** 128 - 1
I64_MIN_MAGNITUDE = 2 ** 63


class RustError(Exception):
    def __init__(self, kind, offset, extra=None):
        super().__init__(kind, offset)
        self.kind = kind
        self.offset = offset
        self.extra = extra


# ---------------------------------------------------------------- preflight


class Preflight:
    """preflight.rs `Scanner::run(false, false)` with `lexical_unbounded` limits.

    Only the refusals matter: the unbounded limits never fire except depth.
    """

    def __init__(self, b, offset, root_depth):
        self.b = b
        self.offset = offset
        self.root_depth = root_depth
        self.frames = []            # [state, entries]
        self.root_complete = False

    def err(self, kind):
        raise RustError(kind, min(self.offset, len(self.b)))

    def peek(self):
        return self.b[self.offset] if self.offset < len(self.b) else None

    def bump(self):
        c = self.peek()
        if c is None:
            return None
        self.offset += 1
        return c

    def skip_whitespace(self):
        while self.peek() in WS:
            self.offset += 1

    def expect(self, byte, kind):
        if self.bump() != byte:
            self.err(kind)

    def start_value(self):
        depth = self.root_depth + len(self.frames)
        if depth > MAX_JSON_VALUE_NESTING_DEPTH:
            raise RustError("nesting", self.offset, depth)
        self.skip_whitespace()
        c = self.peek()
        if c == 0x7B:
            self.bump()
            self.push(["ObjectFirstKeyOrEnd", 0])
        elif c == 0x5B:
            self.bump()
            self.push(["ArrayFirstOrEnd", 0])
        elif c == 0x22:
            self.parse_string()
            self.complete_scalar()
        elif c == 0x74:
            self.parse_literal(b"true")
            self.complete_scalar()
        elif c == 0x66:
            self.parse_literal(b"false")
            self.complete_scalar()
        elif c == 0x6E:
            self.parse_literal(b"null")
            self.complete_scalar()
        elif c == 0x2D or (c is not None and 0x30 <= c <= 0x39):
            self.parse_number()
            self.complete_scalar()
        elif c is not None:
            self.err("unexpected_token")
        else:
            self.err("unexpected_end")

    def push(self, frame):
        if len(self.frames) >= MAX_JSON_VALUE_NESTING_DEPTH:
            raise RustError("nesting", self.offset, self.root_depth + len(self.frames))
        self.frames.append(frame)

    def complete_scalar(self):
        if not self.frames:
            self.root_complete = True

    def close_container(self):
        self.frames.pop()
        if not self.frames:
            self.root_complete = True

    def parse_literal(self, lit):
        if self.b[self.offset:self.offset + len(lit)] != lit:
            self.err("invalid_literal")
        self.offset += len(lit)

    def is_digit(self):
        c = self.peek()
        return c is not None and 0x30 <= c <= 0x39

    def parse_number(self):
        if self.peek() == 0x2D:
            self.offset += 1
        c = self.peek()
        if c == 0x30:
            self.offset += 1
            if self.is_digit():
                self.err("leading_zero")
        elif c is not None and 0x31 <= c <= 0x39:
            self.offset += 1
            while self.is_digit():
                self.offset += 1
        else:
            self.err("invalid_number")
        if self.peek() == 0x2E:
            self.offset += 1
            d = self.offset
            while self.is_digit():
                self.offset += 1
            if self.offset == d:
                self.err("invalid_number")
        if self.peek() in (0x65, 0x45):
            self.offset += 1
            if self.peek() in (0x2B, 0x2D):
                self.offset += 1
            d = self.offset
            while self.is_digit():
                self.offset += 1
            if self.offset == d:
                self.err("invalid_number")

    def parse_string(self):
        self.expect(0x22, "invalid_string")
        while True:
            # plain_string_prefix: bytes other than '"', '\\' and 0x00..0x1f
            while self.offset < len(self.b):
                c = self.b[self.offset]
                if c == 0x22 or c == 0x5C or c <= 0x1F:
                    break
                self.offset += 1
            c = self.bump()
            if c is None:
                self.err("invalid_string")
            if c == 0x22:
                return
            if c == 0x5C:
                e = self.bump()
                if e is None:
                    self.err("invalid_escape")
                if e in b'"\\/bfnrt':
                    continue
                if e == 0x75:
                    self.parse_unicode_escape()
                    continue
                self.err("invalid_escape")
            self.err("invalid_string")

    def parse_unicode_escape(self):
        high = self.parse_hex_quad()
        if 0xD800 <= high <= 0xDBFF:
            self.expect(0x5C, "invalid_unicode_escape")
            self.expect(0x75, "invalid_unicode_escape")
            low = self.parse_hex_quad()
            if not (0xDC00 <= low <= 0xDFFF):
                self.err("invalid_unicode_escape")
            return
        if 0xDC00 <= high <= 0xDFFF:
            raise RustError("unexpected_low_surrogate", max(self.offset - 1, 0))

    def parse_hex_quad(self):
        v = 0
        for _ in range(4):
            d = self.bump()
            if d is None:
                self.err("invalid_unicode_escape")
            if 0x30 <= d <= 0x39:
                n = d - 0x30
            elif 0x61 <= d <= 0x66:
                n = d - 0x61 + 10
            elif 0x41 <= d <= 0x46:
                n = d - 0x41 + 10
            else:
                self.err("invalid_unicode_escape")
            v = (v << 4) | n
        return v

    def run(self):
        self.skip_whitespace()
        self.start_value()
        while not self.root_complete:
            self.skip_whitespace()
            f = self.frames[-1]
            s = f[0]
            if s == "ArrayFirstOrEnd":
                if self.peek() == 0x5D:
                    self.offset += 1
                    self.close_container()
                else:
                    f[1] += 1
                    f[0] = "ArrayCommaOrEnd"
                    self.start_value()
            elif s == "ArrayValue":
                if self.peek() == 0x5D:
                    self.err("trailing_array_comma")
                f[1] += 1
                f[0] = "ArrayCommaOrEnd"
                self.start_value()
            elif s == "ArrayCommaOrEnd":
                c = self.bump()
                if c == 0x2C:
                    f[0] = "ArrayValue"
                elif c == 0x5D:
                    self.close_container()
                else:
                    self.err("invalid_array")
            elif s == "ObjectFirstKeyOrEnd":
                if self.peek() == 0x7D:
                    self.offset += 1
                    self.close_container()
                else:
                    f[1] += 1
                    self.parse_string()
                    f[0] = "ObjectColon"
            elif s == "ObjectKey":
                if self.peek() == 0x7D:
                    self.err("trailing_object_comma")
                f[1] += 1
                self.parse_string()
                f[0] = "ObjectColon"
            elif s == "ObjectColon":
                if self.peek() != 0x3A:
                    self.err("expected_colon")
                self.offset += 1
                f[0] = "ObjectValue"
            elif s == "ObjectValue":
                f[0] = "ObjectCommaOrEnd"
                self.start_value()
            elif s == "ObjectCommaOrEnd":
                c = self.bump()
                if c == 0x2C:
                    f[0] = "ObjectKey"
                elif c == 0x7D:
                    self.close_container()
                else:
                    self.err("invalid_object")
        return self.offset


# --------------------------------------------------------------------- walk


def rust_f64_is_infinite(num):
    """`num_slice.parse::<f64>()` then `is_finite()` (lib.rs parse_number_value).

    Rust core::num::dec2flt is correctly rounding for the decimal it builds;
    the explicit exponent saturates: digits are folded while the running
    value is below 0x10000 (parse.rs `parse_scientific`, decimal_seq.rs
    `parse_decimal_seq`).  The value is therefore
    digits * 10^(saturated_exponent - fraction_digits).
    """
    s = num
    if s[:1] == b"-":
        s = s[1:]
    e_pos = max(s.find(b"e"), s.find(b"E"))
    exp = 0
    mant = s
    if e_pos >= 0:
        mant = s[:e_pos]
        es = s[e_pos + 1:]
        neg = False
        if es[:1] in (b"+", b"-"):
            neg = es[:1] == b"-"
            es = es[1:]
        for ch in es:
            if exp < 0x10000:
                exp = 10 * exp + (ch - 0x30)
        if neg:
            exp = -exp
    if b"." in mant:
        ip, fp = mant.split(b".")
    else:
        ip, fp = mant, b""
    digits = int((ip + fp).decode() or "0")
    e10 = exp - len(fp)
    if digits == 0:
        return False
    k = len(str(digits))
    # magnitude in [10^(k-1+e10), 10^(k+e10))
    if k - 1 + e10 >= 309:
        return True
    if k + e10 <= 308:
        return False
    if e10 >= 0:
        v = Fraction(digits * 10 ** e10)
    else:
        v = Fraction(digits, 10 ** (-e10))
    return v >= F64_INF_THRESHOLD


def cpython_f64_is_infinite(num):
    """Cross-check: CPython's correctly rounded float() on the same decimal
    with the exponent saturated as Rust does."""
    s = num.decode()
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    for sep in ("e", "E"):
        if sep in s:
            m, es = s.split(sep)
            sign = ""
            if es[:1] in "+-":
                sign, es = es[:1], es[1:]
            exp = 0
            for ch in es:
                if exp < 0x10000:
                    exp = 10 * exp + int(ch)
            s = m + "e" + ("-" if sign == "-" else "") + str(exp)
            break
    x = float(s)
    return x == float("inf")


def number_refused(num):
    """None when accepted, else the Rust message kind."""
    neg = num[:1] == b"-"
    body = num[1:] if neg else num
    is_float = (b"." in body) or (b"e" in body) or (b"E" in body)
    if is_float:
        a = rust_f64_is_infinite(num)
        b = cpython_f64_is_infinite(num)
        assert a == b, ("float oracle disagreement", num[:80], a, b)
        return "nan_inf" if a else None
    if neg and body == b"0":
        return None                       # Number::from_f64(-0.0)
    v = int(body.decode())
    if not neg:
        return None if v <= U128_MAX else "int_range"
    return None if v <= I64_MIN_MAGNITUDE else "int_range"


def decode_string(b, i):
    """Decode the string token at b[i] == '"' (already lexically valid).
    Returns (decoded str, index after closing quote)."""
    assert b[i] == 0x22
    i += 1
    out = []
    while True:
        c = b[i]
        if c == 0x22:
            return "".join(out), i + 1
        if c == 0x5C:
            e = b[i + 1]
            i += 2
            if e == 0x75:
                v = int(b[i:i + 4], 16)
                i += 4
                if 0xD800 <= v <= 0xDBFF:
                    lo = int(b[i + 2:i + 6], 16)
                    i += 6
                    v = 0x10000 + ((v - 0xD800) << 10) + (lo - 0xDC00)
                out.append(chr(v))
            else:
                out.append({0x22: '"', 0x5C: "\\", 0x2F: "/", 0x62: "\b",
                            0x66: "\f", 0x6E: "\n", 0x72: "\r", 0x74: "\t"}[e])
            continue
        # raw UTF-8 scalar
        w = 1 if c < 0x80 else 2 if c < 0xE0 else 3 if c < 0xF0 else 4
        out.append(b[i:i + w].decode("utf-8"))
        i += w


def skip_ws(b, i):
    while i < len(b) and b[i] in WS:
        i += 1
    return i


def number_token_end(b, i):
    """End of the (lexically valid) number token at i: parse_number_value's
    `-? digits (. digits)? ([eE] [+-]? digits)?`."""
    n = len(b)

    def digits(j):
        while j < n and 0x30 <= b[j] <= 0x39:
            j += 1
        return j

    j = i + 1 if b[i] == 0x2D else i
    j = digits(j)
    if j < n and b[j] == 0x2E:
        j = digits(j + 1)
    if j < n and b[j] in (0x65, 0x45):
        j += 1
        if j < n and b[j] in (0x2B, 0x2D):
            j += 1
        j = digits(j)
    return j


def walk(b, start):
    """`skip_value_at_depth` after its preflight: the iterative walk with a
    key set per object.  Lexical errors cannot occur here (preflight passed);
    returns the end offset or raises the first number/duplicate error."""
    i = start
    stack = []   # each: ("a",) or ("o", set, pending_key, pending_key_offset)

    def read_key(i):
        i = skip_ws(b, i)
        key_at = i
        k, i = decode_string(b, i)
        i = skip_ws(b, i)
        assert b[i] == 0x3A
        return k, key_at, i + 1

    while True:
        i = skip_ws(b, i)
        c = b[i]
        if c == 0x7B:
            i = skip_ws(b, i + 1)
            if b[i] == 0x7D:
                i += 1
            else:
                k, at, i = read_key(i)
                stack.append(["o", set(), k, at])
                continue
        elif c == 0x5B:
            i = skip_ws(b, i + 1)
            if b[i] == 0x5D:
                i += 1
            else:
                stack.append(["a"])
                continue
        elif c == 0x22:
            _, i = decode_string(b, i)
        elif c == 0x74:
            i += 4
        elif c == 0x66:
            i += 5
        elif c == 0x6E:
            i += 4
        else:
            e = number_token_end(b, i)
            kind = number_refused(b[i:e])
            if kind:
                raise RustError(kind, e)
            i = e
        while True:
            if not stack:
                return i
            f = stack[-1]
            i = skip_ws(b, i)
            if f[0] == "a":
                if b[i] == 0x2C:
                    i = skip_ws(b, i + 1)
                    break
                assert b[i] == 0x5D
                i += 1
                stack.pop()
            else:
                if f[2] in f[1]:
                    raise RustError("duplicate", f[3], f[2])
                f[1].add(f[2])
                if b[i] == 0x2C:
                    k, at, i = read_key(i + 1)
                    f[2], f[3] = k, at
                    break
                assert b[i] == 0x7D
                i += 1
                stack.pop()


def decide(data, root_depth=1):
    """Returns (accepted, kind, offset).  `kind` is None when accepted."""
    try:
        data.decode("utf-8")
    except UnicodeDecodeError as e:
        return False, "utf8", e.start
    if root_depth == 0:
        return False, "root_depth", 0
    try:
        start = skip_ws(data, 0)
        Preflight(data, start, root_depth).run()
        end = walk(data, start)
        e = skip_ws(data, end)
        if e != len(data):
            raise RustError("trailing", e)
        return True, None, None
    except RustError as err:
        return False, err.kind, err.offset


if __name__ == "__main__":
    import sys
    for arg in sys.argv[1:]:
        print(arg, decide(arg.encode()))
