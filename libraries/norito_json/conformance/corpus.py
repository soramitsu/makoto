"""The texts the harness runs, built the same way every time (fixed seed).

Every production of the grammar and every error class appears by hand first; then
come mutations of sound texts, so that errors stand at many different offsets.
"""

import random

SEED = 20261223


def _numbers():
    whole = [b"0", b"1", b"9", b"10", b"123", b"00", b"01", b"-", b"-0", b"-00", b"-01", b"-1",
             b"+1", b"--1", b"-a", b".5", b"-.5", b"1.", b"1.e1", b"1.5", b"0.0", b"0.50",
             b"1e", b"1e+", b"1e-", b"1e5", b"1E5", b"1e+5", b"1e-5", b"1e05", b"1ee5", b"1e5.5",
             b"1.5e3", b"1.5E-3", b"0e0", b"-0e0", b"-0.0", b"1.5.5", b"1_000", b"0x10", b"1f"]
    limits = []
    for v in (2 ** 63, 2 ** 64, 2 ** 127, 2 ** 128, 10 ** 18, 10 ** 19, 10 ** 38, 10 ** 39):
        for d in (-1, 0, 1):
            limits += [b"%d" % (v + d), b"-%d" % (v + d)]
    limits += [b"9" * k for k in (19, 20, 38, 39, 40, 400)]
    limits += [b"-" + b"9" * k for k in (18, 19, 20, 400)]
    t = 2 ** 1024 - 2 ** 970
    digits = b"%d" % t
    floats = [b"1e308", b"1e309", b"-1e309", b"1.7976931348623157e308",
              b"1.7976931348623158e308", b"1.7976931348623159e308", b"17976931348623159e292",
              b"0." + b"0" * 400 + b"1", b"1e-400", b"0e999999", b"0.0e999999999999",
              b"1e65535", b"1e65536", b"1e99999999999999999999", b"1e-99999999999999999999",
              digits + b".0", digits + b"e0", b"%d.0" % (t - 1), b"%d.0" % (t + 1),
              b"%d.9" % (t - 1), b"%de-1" % (t * 10), b"%de-1" % (t * 10 - 1),
              digits[:1] + b"." + digits[1:] + b"e308",
              digits[:1] + b"." + digits[1:] + b"0001e308",
              digits[:1] + b"." + digits[1:-1] + b"e308",
              digits[:17] + b"." + digits[17:] + b"e292",
              b"0." + digits + b"e309", b"0.000" + digits + b"e312", b"0.000" + digits + b"e311",
              b"0." + b"9" * 400 + b"e309", b"9" * 308 + b".5", b"9" * 309 + b".5",
              b"1" + b"0" * 70000 + b"e-70000", b"0." + b"0" * 70000 + b"1e70001",
              b"1" + b"0" * 660000 + b"e-660000", b"0." + b"0" * 660000 + b"1e660001"]
    return whole + limits + floats


def _strings():
    out = [b'""', b'"a"', b'"', b'"a', b'"\\', b'"\\"', b'"\\q"', b'"\\u"', b'"\\u1', b'"\\u12"',
           b'"\\u123"', b'"\\u1234', b'"\\u1234"', b'"\\u12g4"', b'"\\U1234"', b'"\x7f"',
           b'"\\ud800"', b'"\\ud800\\"', b'"\\ud800\\n"', b'"\\ud800x"', b'"\\ud800\\u"',
           b'"\\ud800\\u0041"', b'"\\ud800\\ud800"', b'"\\ud800\\udbff"', b'"\\ud800\\udc00"',
           b'"\\udbff\\udfff"', b'"\\uDBFF\\uDFFF"', b'"\\udc00"', b'"\\udfff\\ud800"',
           b'"\\ud7ff\\ue000"', b'"\\u0000"', b'"\\ud800\\udc0', b'"\\ud800\\udc"',
           b'"a\nb"', b'"a\\\nb"', "\"é漢😀\"".encode(), "\"\u2028\ufeff\"".encode(),
           b"'a'", b"\"a'b/c\""]
    out += [b'"' + bytes([c]) + b'"' for c in range(0x20)]
    out += [b'"\\' + bytes([c]) + b'"' for c in range(0x20, 0x7F)]
    return out


def _utf8():
    bodies = [b"\x80", b"\xbf", b"\xc0\x80", b"\xc1\xbf", b"\xc2", b"\xc2\x80", b"\xc2\x7f",
              b"\xdf\xbf", b"\xdf\xc0", b"\xe0\x9f\xbf", b"\xe0\xa0\x80", b"\xe0\xa0", b"\xe0",
              b"\xe1\x80\x7f", b"\xec\xbf\xbf", b"\xed\x9f\xbf", b"\xed\xa0\x80", b"\xed\xbf\xbf",
              b"\xee\x80\x80", b"\xef\xbf\xbf", b"\xf0\x8f\xbf\xbf", b"\xf0\x90\x80\x80",
              b"\xf0\x90\x80", b"\xf0\x90", b"\xf0", b"\xf0\x90\x80\x7f", b"\xf0\x90\x7f\x80",
              b"\xf3\xbf\xbf\xbf", b"\xf4\x8f\xbf\xbf", b"\xf4\x90\x80\x80", b"\xf5\x80\x80\x80",
              b"\xff", b"\xfe"]
    out = []
    for b in bodies:
        out += [b'"' + b + b'"', b'"' + b, b, b"[1," + b]
    return out


def _keys():
    pairs = [(b"a", b"a"), (b"a", b"b"), (b"a", b"\\u0061"), (b"\\u0061", b"\\u0061"),
             (b"", b""), (b"", b"a"), (b"a", b"A"), (b"a", b"ab"), (b"ab", b"a"),
             (b"\\n", b"\\u000a"), (b"\\n", b"\\u000A"), (b"\\/", b"/"), (b"\\\\", b"\\u005c"),
             (b'\\"', b"\\u0022"), (b"\\b", b"\\u0008"), (b"\\f", b"\\u000c"), (b"\\t", b"\\u0009"),
             (b"\\r", b"\\u000d"), (b"\\t", b"\\n"),
             ("é".encode(), b"\\u00e9"), ("é".encode(), b"\\u00c9"), ("漢".encode(), b"\\u6f22"),
             ("😀".encode(), b"\\ud83d\\ude00"), ("😀".encode(), b"\\ud83d\\ude01"),
             ("e\u0301".encode(), "é".encode()), (b"\\u0000", b"\\u0000"), (b"\x7f", b"\\u007f"),
             ("\u0800".encode(), b"\\u0800"), ("\uffff".encode(), b"\\uffff"),
             ("\U0010ffff".encode(), b"\\udbff\\udfff"), ("\u07ff".encode(), b"\\u07ff")]
    out = []
    for a, b in pairs:
        out.append(b'{"%s":1,"%s":2}' % (a, b))
        out.append(b'{"%s":1,"z":0,"%s":2 }' % (a, b))
    out += [b'{"a":1,"b":2,"b":3,"a":4}', b'{"a":{"a":1},"b":{"a":1}}', b'{"a":{"b":1,"b":2},"a":3}',
            b'{"a":1,"a":{"b":1,"b":2}}', b'{"a":1,"a":1e999}', b'{"a":1e999,"a":1}',
            b'{"a":1,"a":01}', b'{"a":1,"a":2} x', b'{"a":1,"a"\n:\t2\n\n,"c":1}',
            b'[{"a":1},{"a":1}]', b'[{"a":1,"a":1}]', b'{"a":[{"b":0},{"b":0,"b":0}]}']
    for count in (15, 16, 17, 40, 300):
        names = [b"k%d" % i for i in range(count)]
        body = [b'"%s":%d' % (k, i) for i, k in enumerate(names)]
        out.append(b"{" + b",".join(body) + b"}")
        for at in (0, count // 2, count - 1):
            out.append(b"{" + b",".join(body + [b'"%s":0' % names[at]]) + b"}")
        out.append(b"{" + b",".join(reversed(body)) + b"}")
    return out


def _containers():
    out = [b"[]", b"{}", b"[ ]", b"{ }", b"[1]", b"[1,2]", b"[1,]", b"[,1]", b"[,]", b"[1,,2]", b"[1 2]",
           b"[1", b"[1,", b"[", b"{", b"]", b"}", b"[}", b"{]", b"[1}", b'{"a":1]', b'{"a":1,}',
           b'{"a":1,,"b":2}', b'{,"a":1}', b'{"a"}', b'{"a":}', b'{"a" 1}', b'{"a":1 "b":2}', b'{a:1}',
           b"{1:2}", b"{'a':1}", b'{"a"', b'{"a":', b'{"a":1', b'{"a":1,', b'{"a', b'{"a":1,"b"',
           b'{"a"::1}', b'{"a",1}', b"[[[]]]", b'{"a":{"b":[]}}', b"[{}]", b"[{},[]]",
           b" \t\r\n[ 1 , 2 ] \n", b'\n{ "a" : 1 , "b" : [ ] }\n', b"[1]]", b"{}{}", b"1 2", b"null,",
           b"[1]\x00", b"[1]\x0b", b"\x0c1", b"\xc2\xa01", b"\xef\xbb\xbf{}", b"/**/1", b"[1]//x",
           b"[true false]", b"[null]", b"[\n\n 1,\n  x]", b"", b" ", b"\n\n", b"[1,\n2,\n\n]"]
    return out


def _literals():
    out = []
    for w in (b"true", b"false", b"null"):
        out += [w, w[:-1], w + b"x", w.upper(), w.capitalize(), w + w, b"[" + w + b"]", b"[" + w[:-1] + b"]"]
        out += [w[:k] for k in range(1, len(w))]
    return out + [b"nan", b"NaN", b"inf", b"Infinity", b"-Infinity", b"undefined", b"tru\x65", b"nulL"]


def _depths():
    """(root depth, text)"""
    out = []
    for total in (1, 2, 3, 31, 32, 33, 34, 35, 60):
        for core, close in ((b"", b""), (b"1", b""), (b"x", b""), (b"[]", b""), (b"{}", b""), (b"01", b"")):
            text = b"[" * total + core + b"]" * total
            out.append((1, text))
            text = b'{"a":' * total + (core or b"0") + b"}" * total
            out.append((1, text))
        out.append((1, b"[" * total))
        out.append((1, b"[" * total + b"]" * (total - 1)))
    for root in (0, 1, 2, 32, 33, 34, 100):
        for text in (b"1", b"[]", b"[1]", b"[[]]", b"[[1]]", b"", b"x", b'{"a":[]}', b"[1,[2]]", b"1 1"):
            out.append((root, text))
    return out


def _unexpected():
    """Every ASCII byte, and one character per UTF-8 lead byte, where a value should start."""
    out = [bytes([c]) for c in range(0x80)]
    out += [b"[" + bytes([c]) + b"]" for c in range(0x80)]
    for lead in range(0xC2, 0xF5):
        tail = {0xE0: b"\xa0\x80", 0xF0: b"\x90\x80\x80"}.get(
            lead, b"\x80" * (1 if lead < 0xE0 else 2 if lead < 0xF0 else 3))
        out.append(b"[1,\n" + bytes([lead]) + tail + b"]")
    return out


def _sound(rng, depth):
    kind = rng.randrange(9 if depth else 6)
    ws = lambda: bytes(rng.choice(b" \n\t\r") for _ in range(rng.choice((0, 0, 0, 1, 2))))
    if kind == 0:
        return rng.choice([b"true", b"false", b"null"])
    if kind in (1, 2):
        return rng.choice([b"0", b"-0", b"%d" % rng.randrange(-10 ** 6, 10 ** 21), b"%d.%d" % (rng.randrange(100), rng.randrange(1000)),
                           b"%de%d" % (rng.randrange(1, 99), rng.randrange(-320, 320)), b"-%d.5E+2" % rng.randrange(50)])
    if kind in (3, 4, 5):
        return _name(rng)
    count = rng.randrange(5)
    if kind in (6, 7):
        items = [ws() + _sound(rng, depth - 1) + ws() for _ in range(count)]
        return b"[" + (b",".join(items) or ws()) + b"]"
    items = [ws() + _name(rng) + ws() + b":" + ws() + _sound(rng, depth - 1) + ws() for _ in range(count)]
    return b"{" + (b",".join(items) or ws()) + b"}"


def _name(rng):
    parts = [b"a", b"b", b"c", b"\\n", b"\\u0061", b"\\ud83d\\ude00", "é".encode(), "😀".encode(), b"\\\\", b"\\u00e9", b"/", b" "]
    return b'"' + b"".join(rng.choice(parts) for _ in range(rng.randrange(4))) + b'"'


def _mutated(rng, count):
    out = []
    alphabet = b'{}[],:"\\ 019-+.eEtfnu\n\x00\x80\xc3\xffdD8'
    while len(out) < count:
        text = bytearray(_sound(rng, 4))
        out.append(bytes(text))
        for _ in range(3):
            t = bytearray(text)
            for _ in range(rng.choice((1, 1, 1, 2))):
                at = rng.randrange(len(t) + 1)
                action = rng.randrange(4)
                if action == 0 and at < len(t):
                    del t[at]
                elif action == 1:
                    t.insert(at, rng.choice(alphabet))
                elif action == 2 and at < len(t):
                    t[at] = rng.choice(alphabet)
                else:
                    del t[at:]
            out.append(bytes(t))
    return out[:count]


def _short():
    """Every text of up to three bytes over the characters the grammar is made of."""
    alphabet = b'{}[],:"\\ 01-.e'
    out = [b""]
    level = [b""]
    for _ in range(3):
        level = [t + bytes([c]) for t in level for c in alphabet]
        out += level
    return out


def _many():
    """Objects around and above the size where the library sorts keys (24), in random
    order, with 0 to 3 repeated keys, some of them spelled as escapes."""
    rng = random.Random(SEED + 1)
    out = []
    for count in [22, 23, 24, 25, 26, 27, 31, 32, 33, 64, 100] * 6 + [1000, 1000, 1000, 6000, 6000]:
        for repeats in range(4):
            keys = rng.sample(range(10 ** 5), count)
            keys += [rng.choice(keys) for _ in range(repeats)]
            rng.shuffle(keys)
            members = []
            for k in keys:
                name = b"%x" % k
                if rng.random() < 0.3:
                    name = b"\\u%04x" % name[0] + name[1:]
                value = rng.choice([b"0", b"[]", b'{"a":1}', b'"x"', b" null ", b"[1,2]"])
                members.append(b'"%s":%s' % (name, value))
            text = b"{" + b",".join(members) + b"}"
            out.append(text)
            if repeats == 1:
                out.append(b'{"q":' + text + b',"q":1e999}')
                out.append(text[:-1] + b',"zz":1e999}')
    return out


def cases(mutations=20000):
    """[(group, root_depth, text)], without repeats."""
    rng = random.Random(SEED)
    out, seen = [], set()

    def add(group, items):
        for item in items:
            root, text = item if isinstance(item, tuple) else (1, item)
            if (root, text) not in seen:
                seen.add((root, text))
                out.append((group, root, text))

    numbers = _numbers()
    add("number", numbers)
    add("number", [b"[" + t + b",0]" for t in numbers if len(t) < 1000])
    strings = _strings()
    add("string", strings)
    add("string", [b"{" + t + b":0}" for t in strings])
    add("utf8", _utf8())
    add("key", _keys())
    add("container", _containers())
    add("literal", _literals())
    add("depth", _depths())
    add("unexpected", _unexpected())
    add("short", _short())
    add("mutated", _mutated(rng, mutations))
    add("many keys", _many())
    return out


def error_class(refusal):
    """The class a refusal is counted under: its message for `WithPos`, else its variant."""
    if refusal.variant == "WithPos":
        return refusal.fields["msg"]
    if refusal.variant == "Utf8Error":
        return "Utf8Error incomplete" if refusal.fields["error_len"] is None else "Utf8Error invalid"
    return refusal.variant


# Every refusal the Rust can give through `validate_json_at_depth` and `from_utf8`.
EXPECTED = [
    "unexpected end of JSON", "trailing comma in array", "trailing comma in object",
    "expected ':'", "invalid JSON array", "invalid JSON object", "invalid JSON string",
    "invalid JSON string escape", "invalid JSON Unicode escape", "unexpected low surrogate",
    "invalid JSON number", "leading zeros are not allowed in JSON numbers",
    "invalid JSON literal", "integer out of range", "NaN/Inf", "UnexpectedCharacter",
    "TrailingCharacters", "DuplicateField", "NestingDepthExceeded", "Message",
    "Utf8Error incomplete", "Utf8Error invalid",
]

# (what is wrong, text in norito_ref.py, its replacement): one false rule each. Two texts
# and two replacements where the rule stands in both passes.
WRONG = [
    ("one level more is allowed", "if depth > MAX_DEPTH:", "if depth > MAX_DEPTH + 1:"),
    ("one level less is allowed", "if depth > MAX_DEPTH:", "if depth > MAX_DEPTH - 1:"),
    ("root depth 0 is accepted", "if root_depth == 0:", "if root_depth < 0:"),
    ("a leading zero is accepted",
     'if b[integer:integer + 1] == b"0" and', 'if b[integer:integer + 1] == b"x" and'),
    ("a fraction may be empty", "if end == fraction:", "if end < fraction:"),
    ("an exponent may be empty", "if end == exponent:", "if end < exponent:"),
    ("i64::MIN is refused", "if int(text) < -2 ** 63:", "if int(text) <= -2 ** 63:"),
    ("i64::MIN - 1 is accepted", "if int(text) < -2 ** 63:", "if int(text) < -2 ** 63 - 1:"),
    ("u128::MAX is refused", "elif int(text) >= 2 ** 128:", "elif int(text) >= 2 ** 128 - 1:"),
    ("2^128 is accepted", "elif int(text) >= 2 ** 128:", "elif int(text) > 2 ** 128:"),
    ("integers stop at u64::MAX", "elif int(text) >= 2 ** 128:", "elif int(text) >= 2 ** 64:"),
    ("the overflow threshold itself is finite",
     "* Fraction(10) ** scale < F64_OVERFLOW", "* Fraction(10) ** scale <= F64_OVERFLOW"),
    ("exponent digits never saturate", "if folded < 0x10000:", "if folded >= 0:"),
    ("a control character may stand in a string",
     "if byte is None or byte < 0x20:", "if byte is None or byte < 0x1F:"),
    ("a lone low surrogate is accepted",
     "elif 0xDC00 <= high <= 0xDFFF:", "elif 0xDC01 <= high <= 0xDFFF:"),
    ("a high surrogate may be followed by any escape",
     "if not 0xDC00 <= self.hex_quad() <= 0xDFFF:", "if not 0 <= self.hex_quad() <= 0xDFFF:"),
    ("a trailing comma is accepted",
     ("                if self.peek() == end:\n                    self.refuse(\"TrailingArrayComma\"",
      "            self.whitespace()\n            return True\n"),
     ("                if False:\n                    self.refuse(\"TrailingArrayComma\"",
      "            self.whitespace()\n            return not self.take(end)\n")),
    ("equal keys are accepted", "if frame[1] in frame[0]:", "if False:"),
    ("keys are compared as they are written",
     "        key = self.string()\n",
     "        start = self.i\n        self.string()\n        key = self.b[start:self.i]\n"),
    ("trailing characters are accepted", "    if walk.i < len(b):", "    if False:"),
    ("text that is not UTF-8 is accepted",
     "    if refusal is not None:\n        return refusal\n", ""),
    ("a new line starts at column 0", "line, col = line + 1, 1", "line, col = line + 1, 0"),
    ("UTF-8 errors report one byte too few", "                return refuse(k)",
     "                return refuse(max(k - 1, 1))"),
    ("a duplicate is recorded before errors in its value are looked for",
     "                        frame[1] = self.object_key()\n",
     "                        frame[1] = self.object_key()\n"
     "                        if frame[1] in frame[0]:\n"
     "                            raise Refusal(\"DuplicateField\", field=frame[1])\n"),
    ("the depth error comes after an unexpected end",
     "        depth = self.root_depth + len(self.frames)\n",
     "        depth = self.root_depth + len(self.frames)\n"
     "        if self.peek() is None:\n            self.refuse(\"UnexpectedEnd\")\n"),
]
