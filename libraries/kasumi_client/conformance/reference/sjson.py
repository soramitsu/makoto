"""serde / serde_json behaviour that the Kasumi client's reply checks depend on.

The Kasumi workspace patches serde_json to the vendored copy at
kasumi/vendor/serde_json-1.0.151 with the features `arbitrary_precision`
(workspace Cargo.toml:17) and `raw_value` (kasumi-client Cargo.toml:23).
`preserve_order`, `float_roundtrip` and `unbounded_depth` are off, so:

* `serde_json::Map` is a BTreeMap; duplicate object keys in a `Value` or a
  `BTreeMap` field keep the last value.
* Typed integers and floats go through `Deserializer::deserialize_number`
  (vendor de.rs:319-343, 462-672, 715-746, 838-888): `-0` is F64(-0.0),
  integers above u64::MAX become floats, and f64 overflow is NumberOutOfRange.
* `deserialize_any` (serde `Content`, `Value`) uses the arbitrary-precision
  scanner (vendor de.rs:937-1059): U64 if the lexeme parses as u64, I64 if it
  is negative and parses as i64 (`-0` is I64(0)), otherwise the private number
  map whose key arrives as *bytes* (vendor number.rs:694, value/de.rs:1373-1385).
* The recursion limit is 128 (vendor de.rs check_recursion!): at most 127
  nested containers on recursive paths. `ignore_value` and RawValue capture
  are iterative and unlimited.
* Strings parsed into a type (`parse_str`, read.rs:494-540, 874-965) reject
  lone surrogates and invalid UTF-8. Ignored strings (`ignore_str`,
  read.rs:598-620, 1025-1048) only reject control characters and bad escapes.

The parser below builds a full syntax tree first. Every serde_json syntax
error is also an error of the typed parse (the typed parse consumes all input
and calls `end()`), and every error of these entry points maps to one outcome,
so checking syntax before types does not change any outcome.
"""

import re

RECURSION_LIMIT = 128
U64_MAX = (1 << 64) - 1
U32_MAX = (1 << 32) - 1
I64_MAX = (1 << 63) - 1
I64_MIN = -(1 << 63)
I32_MAX = (1 << 31) - 1
I32_MIN = -(1 << 31)
NUMBER_TOKEN = "$serde_json::private::Number"


class SerdeError(Exception):
    """Any serde_json syntax error or serde data error."""


def fail(why="serde error"):
    raise SerdeError(why)


# ---------------------------------------------------------------------------
# Syntax tree
# ---------------------------------------------------------------------------

class Node:
    """kind: null true false num str arr obj.

    num: val = lexeme (ASCII text, unnormalised).
    str: val = decoded text, ok = valid for a typed parse (no lone surrogate,
         valid UTF-8).
    arr: items = [Node]; obj: items = [(key Node, value Node)].
    For containers ok = every string inside (keys included) is ok, and
    depth = nesting of containers (0 for scalars).
    start/end = byte span in the parsed input (RawValue capture).
    """

    __slots__ = ("kind", "start", "end", "val", "ok", "items", "depth")

    def __init__(self, kind, start):
        self.kind = kind
        self.start = start
        self.end = start
        self.val = None
        self.ok = True
        self.items = None
        self.depth = 0

    def __repr__(self):
        return "Node(%s,%r)" % (self.kind, self.val if self.items is None else len(self.items))


_PLAIN = re.compile(rb'[^"\\\x00-\x1f]+')
_HEX = b"0123456789abcdefABCDEF"
_SHORT = {
    ord('"'): b'"', ord("\\"): b"\\", ord("/"): b"/", ord("b"): b"\x08",
    ord("f"): b"\x0c", ord("n"): b"\n", ord("r"): b"\r", ord("t"): b"\t",
}
_WS = b" \t\n\r"


class _Parser:
    def __init__(self, data):
        self.data = bytes(data)
        self.n = len(self.data)

    def skip(self, i):
        data, n = self.data, self.n
        while i < n and data[i] in _WS:
            i += 1
        return i

    def hex4(self, i):
        if i + 4 > self.n:
            fail("eof in escape")
        chunk = self.data[i:i + 4]
        if any(c not in _HEX for c in chunk):
            fail("invalid escape")
        return int(chunk, 16)

    def string(self, i):
        data, n = self.data, self.n
        node = Node("str", i)
        j = i + 1
        buf = bytearray()
        ok = True
        while True:
            m = _PLAIN.match(data, j)
            if m:
                buf += m.group(0)
                j = m.end()
            if j >= n:
                fail("eof in string")
            c = data[j]
            if c == 0x22:
                j += 1
                break
            if c < 0x20:
                fail("control character in string")
            # backslash
            j += 1
            if j >= n:
                fail("eof in string")
            e = data[j]
            if e in _SHORT:
                buf += _SHORT[e]
                j += 1
                continue
            if e != ord("u"):
                fail("invalid escape")
            cp = self.hex4(j + 1)
            j += 5
            if 0xD800 <= cp <= 0xDBFF:
                if (j + 6 <= n and data[j] == 0x5C and data[j + 1] == ord("u")
                        and all(x in _HEX for x in data[j + 2:j + 6])):
                    low = int(data[j + 2:j + 6], 16)
                    if 0xDC00 <= low <= 0xDFFF:
                        buf += chr(0x10000 + ((cp - 0xD800) << 10) + (low - 0xDC00)).encode("utf-8")
                        j += 6
                        continue
                ok = False
                buf += chr(cp).encode("utf-8", "surrogatepass")
            elif 0xDC00 <= cp <= 0xDFFF:
                ok = False
                buf += chr(cp).encode("utf-8", "surrogatepass")
            else:
                buf += chr(cp).encode("utf-8")
        try:
            node.val = buf.decode("utf-8")
        except UnicodeDecodeError:
            ok = False
            node.val = buf.decode("utf-8", "surrogateescape")
        node.ok = ok
        node.end = j
        return node

    def number(self, i):
        data, n = self.data, self.n
        node = Node("num", i)
        j = i
        if data[j] == 0x2D:
            j += 1
        if j >= n:
            fail("eof in number")
        if data[j] == 0x30:
            j += 1
            if j < n and 0x30 <= data[j] <= 0x39:
                fail("leading zero")
        elif 0x31 <= data[j] <= 0x39:
            j += 1
            while j < n and 0x30 <= data[j] <= 0x39:
                j += 1
        else:
            fail("invalid number")
        if j < n and data[j] == 0x2E:
            j += 1
            if not (j < n and 0x30 <= data[j] <= 0x39):
                fail("invalid fraction")
            while j < n and 0x30 <= data[j] <= 0x39:
                j += 1
        if j < n and data[j] in b"eE":
            j += 1
            if j < n and data[j] in b"+-":
                j += 1
            if not (j < n and 0x30 <= data[j] <= 0x39):
                fail("invalid exponent")
            while j < n and 0x30 <= data[j] <= 0x39:
                j += 1
        node.val = data[i:j].decode("ascii")
        node.end = j
        return node

    def scalar(self, i):
        data = self.data
        c = data[i]
        if c == 0x22:
            return self.string(i)
        if c == 0x2D or 0x30 <= c <= 0x39:
            return self.number(i)
        for word, kind in ((b"null", "null"), (b"true", "true"), (b"false", "false")):
            if data.startswith(word, i):
                node = Node(kind, i)
                node.end = i + len(word)
                return node
        fail("expected value")

    def key(self, i):
        i = self.skip(i)
        if i >= self.n or self.data[i] != 0x22:
            fail("key must be a string")
        key = self.string(i)
        i = self.skip(key.end)
        if i >= self.n or self.data[i] != 0x3A:
            fail("expected colon")
        return key, i + 1

    def value(self, i):
        """Iterative value parser; returns (node, index after it)."""
        data, n = self.data, self.n
        stack = []  # [container, pending key]
        while True:
            i = self.skip(i)
            if i >= n:
                fail("eof while parsing value")
            c = data[i]
            if c == 0x5B or c == 0x7B:
                node = Node("arr" if c == 0x5B else "obj", i)
                node.items = []
                node.depth = 1
                close = 0x5D if c == 0x5B else 0x7D
                i = self.skip(i + 1)
                if i < n and data[i] == close:
                    node.end = i + 1
                    i += 1
                    done = node
                else:
                    if c == 0x7B:
                        key, i = self.key(i)
                        stack.append([node, key])
                    else:
                        stack.append([node, None])
                    continue
            else:
                done = self.scalar(i)
                i = done.end
            while True:
                if not stack:
                    return done, i
                frame = stack[-1]
                parent = frame[0]
                if parent.kind == "obj":
                    parent.items.append((frame[1], done))
                    parent.ok = parent.ok and frame[1].ok and done.ok
                else:
                    parent.items.append(done)
                    parent.ok = parent.ok and done.ok
                if done.depth + 1 > parent.depth:
                    parent.depth = done.depth + 1
                i = self.skip(i)
                if i >= n:
                    fail("eof in container")
                c = data[i]
                close = 0x5D if parent.kind == "arr" else 0x7D
                if c == 0x2C:
                    i = self.skip(i + 1)
                    if i < n and data[i] == close:
                        fail("trailing comma")
                    if parent.kind == "obj":
                        key, i = self.key(i)
                        frame[1] = key
                    break
                if c == close:
                    parent.end = i + 1
                    i += 1
                    stack.pop()
                    done = parent
                    continue
                fail("expected comma or close")


def parse(data):
    """serde_json::from_slice syntax: one value, whitespace around it."""
    p = _Parser(data)
    node, i = p.value(p.skip(0))
    if p.skip(i) != p.n:
        fail("trailing characters")
    return node


def raw_bytes(data, node):
    return bytes(data)[node.start:node.end]


# ---------------------------------------------------------------------------
# Numbers
# ---------------------------------------------------------------------------

POW10 = [float("1e%d" % k) for k in range(309)]


def _overflow(a, b, c):
    # serde_json de.rs `overflow!(a * 10 + b, c)`
    return a >= c // 10 and (a > c // 10 or b > c % 10)


def _f64_from_parts(positive, significand, exponent):
    # vendor de.rs:672-704 (float_roundtrip off)
    f = float(significand)
    while True:
        a = abs(exponent) if exponent != I32_MIN else 1 << 40
        if a < len(POW10):
            if exponent >= 0:
                f *= POW10[a]
                if f in (float("inf"), float("-inf")):
                    fail("number out of range")
            else:
                f /= POW10[a]
            break
        if f == 0.0:
            break
        if exponent >= 0:
            fail("number out of range")
        f /= 1e308
        exponent += 308
    return f if positive else -f


def _sat_i32(v):
    return max(I32_MIN, min(I32_MAX, v))


class _Num:
    def __init__(self, lex):
        self.s = lex
        self.i = 0

    def peek(self):
        return self.s[self.i] if self.i < len(self.s) else ""

    def digit(self):
        c = self.peek()
        return int(c) if c.isdigit() else None


def _parse_exponent(r, positive, significand, starting_exp):
    r.i += 1  # e/E
    positive_exp = True
    if r.peek() == "+":
        r.i += 1
    elif r.peek() == "-":
        r.i += 1
        positive_exp = False
    exp = r.digit()
    r.i += 1
    while True:
        d = r.digit()
        if d is None:
            break
        r.i += 1
        if _overflow(exp, d, I32_MAX):
            # parse_exponent_overflow
            if significand != 0 and positive_exp:
                fail("number out of range")
            while r.digit() is not None:
                r.i += 1
            return 0.0 if positive else -0.0
        exp = exp * 10 + d
    final = _sat_i32(starting_exp + exp) if positive_exp else _sat_i32(starting_exp - exp)
    return _f64_from_parts(positive, significand, final)


def _parse_decimal(r, positive, significand, exp_before):
    r.i += 1  # '.'
    exp_after = 0
    while True:
        d = r.digit()
        if d is None:
            break
        if _overflow(significand, d, U64_MAX):
            # parse_decimal_overflow: ignore further digits
            exponent = exp_before + exp_after
            while r.digit() is not None:
                r.i += 1
            if r.peek() in ("e", "E"):
                return _parse_exponent(r, positive, significand, exponent)
            return _f64_from_parts(positive, significand, exponent)
        r.i += 1
        significand = significand * 10 + d
        exp_after -= 1
    exponent = exp_before + exp_after
    if r.peek() in ("e", "E"):
        return _parse_exponent(r, positive, significand, exponent)
    return _f64_from_parts(positive, significand, exponent)


def direct_number(lex):
    """deserialize_number: ('u', int) | ('i', int) | ('f', float).

    Raises SerdeError on NumberOutOfRange. `lex` is syntactically valid.
    """
    r = _Num(lex)
    positive = True
    if r.peek() == "-":
        positive = False
        r.i += 1
    first = r.digit()
    r.i += 1
    significand = first
    if first != 0:
        while True:
            d = r.digit()
            if d is None:
                break
            if _overflow(significand, d, U64_MAX):
                # parse_long_integer: count the remaining integer digits
                exponent = 0
                while r.digit() is not None:
                    r.i += 1
                    exponent += 1
                if r.peek() == ".":
                    return ("f", _parse_decimal(r, positive, significand, exponent))
                if r.peek() in ("e", "E"):
                    return ("f", _parse_exponent(r, positive, significand, exponent))
                return ("f", _f64_from_parts(positive, significand, exponent))
            r.i += 1
            significand = significand * 10 + d
    if r.peek() == ".":
        return ("f", _parse_decimal(r, positive, significand, 0))
    if r.peek() in ("e", "E"):
        return ("f", _parse_exponent(r, positive, significand, 0))
    if positive:
        return ("u", significand)
    as_i64 = significand if significand <= I64_MAX else significand - (1 << 64)
    neg = -as_i64
    if neg > I64_MAX:
        neg -= 1 << 64  # wrapping_neg
    if neg >= 0:
        return ("f", -float(significand))
    return ("i", neg)


def normalize_lexeme(lex):
    """The arbitrary-precision scanner's text: `E` becomes `e`, `+` inserted."""
    m = re.match(r"^(-?[0-9]+(?:\.[0-9]+)?)(?:[eE]([+-]?)([0-9]+))?$", lex)
    head, sign, digits = m.group(1), m.group(2), m.group(3)
    if digits is None:
        return head
    return head + "e" + (sign or "+") + digits


def any_number(lex):
    """deserialize_any: ('u', int) | ('i', int) | ('n', normalised lexeme)."""
    if re.fullmatch(r"[0-9]+", lex):
        v = int(lex)
        if v <= U64_MAX:
            return ("u", v)
    elif re.fullmatch(r"-[0-9]+", lex):
        v = int(lex)
        if I64_MIN <= v <= I64_MAX:
            return ("i", v)
    return ("n", normalize_lexeme(lex))


def number_text(lex):
    """serde_json::Number text of a lexeme read through deserialize_any."""
    kind, v = any_number(lex)
    return str(v) if kind in ("u", "i") else v


# ---------------------------------------------------------------------------
# UUID (uuid 1.26.0 parser.rs:147-162 and the hyphenated/simple parsers)
# ---------------------------------------------------------------------------

_HEXSET = set(b"0123456789abcdefABCDEF")


def uuid_parse(text):
    """Uuid::parse_str: 16 bytes or None."""
    b = text.encode("utf-8", "surrogatepass")
    if len(b) == 32:
        s = b
        if all(c in _HEXSET for c in s):
            return bytes.fromhex(s.decode())
        return None
    if len(b) == 36:
        s = b
    elif len(b) == 38 and b[0:1] == b"{" and b[-1:] == b"}":
        s = b[1:-1]
    elif len(b) == 45 and b[:9] == b"urn:uuid:":
        s = b[9:]
    else:
        return None
    if len(s) != 36 or any(s[k] != 0x2D for k in (8, 13, 18, 23)):
        return None
    hexpart = s[0:8] + s[9:13] + s[14:18] + s[19:23] + s[24:36]
    if not all(c in _HEXSET for c in hexpart):
        return None
    return bytes.fromhex(hexpart.decode())


def uuid_text(raw):
    h = raw.hex()
    return "%s-%s-%s-%s-%s" % (h[0:8], h[8:12], h[12:16], h[16:20], h[20:32])


def canonical_non_nil(text):
    """semantic.rs:338-340."""
    raw = uuid_parse(text)
    return raw is not None and raw != bytes(16) and uuid_text(raw) == text


# ---------------------------------------------------------------------------
# Typed deserialisation
#
# Every type function has the signature f(node, mode, depth):
#   mode 'd' = the serde_json Deserializer itself (`depth` = containers already
#              entered on recursive paths), mode 'c' = serde's buffered Content.
# ---------------------------------------------------------------------------

def enter(mode, depth):
    if mode != "d":
        return depth
    if depth + 1 >= RECURSION_LIMIT:
        fail("recursion limit exceeded")
    return depth + 1


def buffer_content(node, depth):
    """Content::deserialize at direct depth `depth` (deserialize_any)."""
    if node.depth and depth + node.depth >= RECURSION_LIMIT:
        fail("recursion limit exceeded")
    if not node.ok:
        fail("invalid string in buffered content")


def is_number_map(node, mode):
    return mode == "c" and node.kind == "num" and any_number(node.val)[0] == "n"


def t_str(node, mode, depth):
    if node.kind == "str" and node.ok:
        return node.val
    fail("expected string")


def t_uint(maximum):
    def f(node, mode, depth):
        if node.kind != "num":
            fail("expected integer")
        kind, v = direct_number(node.val) if mode == "d" else any_number(node.val)
        if kind in ("u", "i") and 0 <= v <= maximum:
            return v
        fail("integer out of range or not an integer")
    return f


t_u64 = t_uint(U64_MAX)
t_usize = t_u64
t_u32 = t_uint(U32_MAX)
t_u16 = t_uint(0xFFFF)
t_u8 = t_uint(0xFF)


def t_i64(node, mode, depth):
    if node.kind != "num":
        fail("expected integer")
    kind, v = direct_number(node.val) if mode == "d" else any_number(node.val)
    if kind in ("u", "i") and I64_MIN <= v <= I64_MAX:
        return v
    fail("expected i64")


def t_f32(node, mode, depth):
    """f32: every number that parses is accepted (`as f32` casts)."""
    if node.kind != "num" or mode != "d":
        fail("expected f32")
    kind, v = direct_number(node.val)
    return float(v)


def t_bool(node, mode, depth):
    if node.kind == "true":
        return True
    if node.kind == "false":
        return False
    fail("expected bool")


def t_option(inner):
    def f(node, mode, depth):
        if node.kind == "null":
            return None
        return inner(node, mode, depth)
    return f


def t_raw(node, mode, depth):
    """&RawValue: captured by ignore_value, no type or depth check."""
    if mode != "d":
        fail("RawValue only from the deserializer")
    return node


def t_ignore(node, mode, depth):
    return None


def t_seq(elem):
    def f(node, mode, depth):
        if node.kind != "arr":
            fail("expected sequence")
        inner = enter(mode, depth)
        return [elem(x, mode, inner) for x in node.items]
    return f


def utf8_key(text):
    return text.encode("utf-8", "surrogatepass")


def t_set(elem):
    """BTreeSet<String>: deduplicated, ordered by bytes."""
    seq = t_seq(elem)

    def f(node, mode, depth):
        return sorted(set(seq(node, mode, depth)), key=utf8_key)
    return f


def t_map(value):
    """BTreeMap<String, V>: last duplicate wins."""
    def f(node, mode, depth):
        if is_number_map(node, mode):
            fail("number map as BTreeMap value")  # value is Content::String
        if node.kind != "obj":
            fail("expected map")
        inner = enter(mode, depth)
        out = {}
        for k, v in node.items:
            if not k.ok:
                fail("invalid key")
            out[k.val] = value(v, mode, inner)
        return out
    return f


REQUIRED = ("required",)
NONE = ("none",)  # plain Option: missing is None in map form only


def default(value):
    return ("default", value)


def t_struct(fields, deny):
    """serde_derive struct: map form or positional sequence form.

    fields: [(name, type function, missing policy)].
    """
    names = {name: (t, policy) for name, t, policy in fields}

    def f(node, mode, depth):
        out = {}
        if node.kind == "arr":
            inner = enter(mode, depth)
            items = node.items
            for index, (name, t, policy) in enumerate(fields):
                if index < len(items):
                    out[name] = t(items[index], mode, inner)
                elif policy[0] == "default":
                    out[name] = policy[1]
                else:
                    fail("invalid length")
            if len(items) > len(fields):
                fail("trailing elements")
            return out
        if is_number_map(node, mode):
            if deny:
                fail("unknown field")
            entries = []
        elif node.kind == "obj":
            inner = enter(mode, depth)
            entries = node.items
        else:
            fail("expected struct")
        for k, v in entries:
            if not k.ok:
                fail("invalid key")
            spec = names.get(k.val)
            if spec is None:
                if deny:
                    fail("unknown field %r" % k.val)
                continue
            if k.val in out:
                fail("duplicate field %r" % k.val)
            out[k.val] = spec[0](v, mode, inner)
        for name, t, policy in fields:
            if name not in out:
                if policy[0] == "default":
                    out[name] = policy[1]
                elif policy[0] == "none":
                    out[name] = None
                else:
                    fail("missing field %r" % name)
        return out
    return f


def t_unit_enum(variants):
    """Unit-variant enum: "name" or {"name": unit}."""
    def f(node, mode, depth):
        if node.kind == "str":
            if node.ok and node.val in variants:
                return node.val
            fail("unknown variant")
        if node.kind == "obj":
            enter(mode, depth)
            if len(node.items) != 1:
                fail("enum map must have one key")
            k, v = node.items[0]
            if not k.ok or k.val not in variants:
                fail("unknown variant")
            if v.kind == "null" or (mode == "c" and v.kind == "obj" and not v.items):
                return k.val
            fail("unit variant value")
        fail("expected enum")
    return f


def t_content_enum(variants):
    """Externally tagged newtype-variant enum read from Content (Result<T, E>)."""
    def f(node, mode, depth):
        assert mode == "c"
        if node.kind == "obj":
            if len(node.items) != 1:
                fail("enum map must have one key")
            k, v = node.items[0]
            if k.val not in variants:
                fail("unknown variant")
            return (k.val, variants[k.val](v, mode, depth))
        if node.kind == "str":
            if node.val in variants:
                fail("newtype variant needs a value")
            fail("unknown variant")
        fail("expected enum")  # includes the private number map (bytes key)
    return f


def t_uuid(node, mode, depth):
    if node.kind == "str" and node.ok:
        raw = uuid_parse(node.val)
        if raw is not None:
            return raw
    fail("invalid uuid")


def t_tagged(tag, variants, deny):
    """Internally tagged enum (serde private/de.rs:816-887, 2956-2997).

    variants: name -> None (unit) or a field list for a struct variant.
    Read from the deserializer only (mode 'd').
    """
    def f(node, mode, depth):
        assert mode == "d"
        if node.kind == "obj":
            inner = enter(mode, depth)
            found = None
            rest = []
            for k, v in node.items:
                if not k.ok:
                    fail("invalid key")
                if k.val == tag:
                    if found is not None:
                        fail("duplicate tag")
                    if v.kind != "str" or not v.ok or v.val not in variants:
                        fail("unknown variant")
                    found = v.val
                else:
                    buffer_content(v, inner)
                    rest.append((k, v))
            if found is None:
                fail("missing tag")
            fields = variants[found]
            if fields is None:
                return (found, None)
            fake = Node("obj", node.start)
            fake.items = rest
            return (found, t_struct(fields, deny)(fake, "c", inner))
        if node.kind == "arr":
            inner = enter(mode, depth)
            if not node.items:
                fail("missing tag")
            first = node.items[0]
            if first.kind != "str" or not first.ok or first.val not in variants:
                fail("unknown variant")
            for x in node.items[1:]:
                buffer_content(x, inner)
            fields = variants[first.val]
            if fields is None:
                if len(node.items) > 1:
                    fail("unit variant with extra elements")
                return (first.val, None)
            fake = Node("arr", node.start)
            fake.items = node.items[1:]
            return (first.val, t_struct(fields, deny)(fake, "c", inner))
        fail("expected tagged enum")
    return f


def t_value(node, mode, depth):
    """serde_json::Value read from Content: returns a serialisation tree."""
    if mode == "d":
        buffer_content(node, depth)
    return value_tree(node)


def value_tree(node):
    k = node.kind
    if k == "null":
        return ("unit",)
    if k == "true":
        return ("bool", True)
    if k == "false":
        return ("bool", False)
    if k == "num":
        return ("number", number_text(node.val))
    if k == "str":
        return ("str", node.val)
    if k == "arr":
        return ("seq", [value_tree(x) for x in node.items])
    entries = {}
    for key, v in node.items:
        entries[key.val] = value_tree(v)  # last duplicate wins
    ordered = sorted(entries.items(), key=lambda kv: utf8_key(kv[0]))
    return ("map", len(ordered), [(("str", key), v) for key, v in ordered])


def from_slice(data, t):
    """serde_json::from_slice::<T>: parse then type at depth 0."""
    return t(parse(data), "d", 0)


# ---------------------------------------------------------------------------
# Serialisation trees
#
#   ("unit",) ("none",) ("bool", b) ("u64", n) ("i64", n) ("str", s)
#   ("number", text)            serde_json::Number (arbitrary_precision)
#   ("some", tree) ("variant", name) ("seq", [tree])
#   ("map", len or None, [(key tree, value tree)])
#   ("struct", name, [(field, tree)])
# ---------------------------------------------------------------------------

def escape(text):
    out = ['"']
    for ch in text:
        o = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif o < 0x20:
            out.append({8: "\\b", 9: "\\t", 10: "\\n", 12: "\\f", 13: "\\r"}.get(o, "\\u%04x" % o))
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def to_json(tree):
    """serde_json::to_vec (compact) of a serialisation tree, as text."""
    k = tree[0]
    if k in ("unit", "none"):
        return "null"
    if k == "bool":
        return "true" if tree[1] else "false"
    if k in ("u64", "i64"):
        return str(tree[1])
    if k == "number":
        return tree[1]
    if k == "str":
        return escape(tree[1])
    if k == "variant":
        return escape(tree[1])
    if k == "some":
        return to_json(tree[1])
    if k == "seq":
        return "[" + ",".join(to_json(x) for x in tree[1]) + "]"
    if k == "map":
        return "{" + ",".join(to_json(key) + ":" + to_json(v) for key, v in tree[2]) + "}"
    if k == "struct":
        return "{" + ",".join(escape(name) + ":" + to_json(v) for name, v in tree[2]) + "}"
    raise ValueError(k)


def json_bytes(tree):
    return to_json(tree).encode("utf-8")


class Bounds(Exception):
    """request.rs `Bounds`: the borrowed walk refused the value."""


class Walk:
    """snapshot_decode/request.rs:20-321, the structural walk before encoding."""

    def __init__(self, limits):
        self.L = limits
        self.depth = 0
        self.nodes = 0
        self.bytes = 0
        self.live = 0
        self.numeric = False

    def node(self, count):
        self.nodes += 1
        self.bytes += count
        if self.nodes > self.L.max_nodes or self.bytes > self.L.max_request_bytes:
            raise Bounds()
        self.check_workspace(self.live)

    def check_workspace(self, live):
        a = self.nodes * 512
        b = self.bytes * 8
        if a > U64_MAX or b > U64_MAX or a + b > U64_MAX or a + b + live > U64_MAX:
            raise Bounds()
        if a + b + live > self.L.max_decoded_bytes:
            raise Bounds()

    def number(self, text):
        if len(text) > self.L.max_number_bytes:
            raise Bounds()
        self.node(0)

    def string(self, text):
        n = len(text.encode("utf-8"))
        if n > self.L.max_string_bytes:
            raise Bounds()
        self.node(n)

    def begin(self, length):
        self.node(0)
        if self.depth >= self.L.max_depth or (
                length is not None and length > max(0, self.L.max_nodes - self.nodes)):
            raise Bounds()
        self.depth += 1

    def visit(self, tree):
        k = tree[0]
        if k in ("unit", "none", "bool"):
            self.node(0)
        elif k in ("u64", "i64"):
            self.number(str(tree[1]))
        elif k == "str":
            if self.numeric:
                n = len(tree[1].encode("utf-8"))
                if n > self.L.max_number_bytes:
                    raise Bounds()
                self.node(n)
            else:
                self.string(tree[1])
        elif k == "variant":
            self.string(tree[1])
        elif k == "some":
            self.node(0)
            self.visit(tree[1])
        elif k == "number":
            # Number::serialize: serialize_struct(TOKEN, 1) + one field whose
            # name is skipped and whose value is the lexeme in numeric mode.
            before = self.numeric
            self.begin(1)
            self.numeric = True
            self.visit(("str", tree[1]))
            self.depth -= 1
            self.numeric = before
        elif k == "seq":
            before = self.numeric
            self.begin(len(tree[1]))
            for x in tree[1]:
                self.visit(x)
            self.depth -= 1
            self.numeric = before
        elif k == "map":
            before = self.numeric
            length = tree[1]
            self.begin(length)
            workspace = (length or 0) * 16
            if workspace > U64_MAX:
                raise Bounds()
            live = self.live + workspace
            if live > U64_MAX:
                raise Bounds()
            self.check_workspace(live)
            self.live = live
            for key, v in tree[2]:
                self.visit(key)
                self.visit(v)
            self.live -= workspace
            self.depth -= 1
            self.numeric = before
        elif k == "struct":
            before = self.numeric
            self.begin(len(tree[2]))
            self.numeric = tree[1] == NUMBER_TOKEN
            for name, v in tree[2]:
                if not self.numeric:
                    self.string(name)
                self.visit(v)
            self.depth -= 1
            self.numeric = before
        else:
            raise ValueError(k)


def walk_ok(tree, limits):
    try:
        Walk(limits).visit(tree)
    except Bounds:
        return False
    return True
