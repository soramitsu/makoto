"""Differential tests of the Makoto json_message module (serde_json lane).

Builds the `message_vectors` driver natively, runs every public function of
json_message over a generated corpus and compares each result with an
expectation derived independently of the Makoto code:

* texts and Unexpected words from conformance/serde_oracle.py (TEXT,
  Unexpected.display, one_of, unknown_field, unknown_variant, missing_field,
  duplicate_field, invalid_length, invalid_type, invalid_value, zmij,
  rust_debug_str, De.position_of_index); this script first checks that each
  of those words is in the Rust sources verbatim (error.rs, serde_core
  de/mod.rs, serde_json de.rs);
* Debug text of non-ASCII strings from conformance/debug/rust_debug_model.py
  (`str_debug_simple` over the Rust 1.99.1 Unicode tables);
* `Unexpected::Char` (the oracle has no case for it): "character `c`" from
  serde_core's Display arm, checked verbatim below;
* `de::Error::custom` after `fix_position`: `parse_line_col` and
  `make_error` transcribed below from error.rs 482-540 (the oracle's
  `data_error` does not apply them).

Every writer runs on a buffer of `cap` bytes filled with 0xFF, and the whole
buffer is compared: on success `out[at..result]` is the text and nothing else
changed; on a refused argument nothing changed; on a refusal for room
`out[..at]` is unchanged and `out[at..]` holds a prefix of the text followed
by untouched bytes (no message text contains 0xFF: they are UTF-8).

Run: python3.12 -I conformance/message/compare_message.py --kamotsu $K
"""
import argparse
import math
import os
import random
import re
import struct
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONFORMANCE = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(CONFORMANCE))
sys.path.insert(0, str(CONFORMANCE / "debug"))
import serde_oracle as so  # noqa: E402
import rust_debug_model as rdm  # noqa: E402

SERDE_JSON = Path("/Users/takemiyamakoto/soramitsudev/kasumi/vendor/serde_json-1.0.151/src")
SERDE_CORE_GLOB = "index.crates.io-*/serde_core-1.0.229/src/de/mod.rs"
U64 = 2**64 - 1
TEXT_MAX = 4096
OUT_MAX = 32768

KINDS = {1: 'Bool', 2: 'Unsigned', 3: 'Signed', 4: 'Float', 5: 'Str', 6: 'Unit', 7: 'Seq',
         8: 'Map', 9: 'UnitVariant', 10: 'Number', 11: 'NewtypeVariant', 12: 'TupleVariant',
         13: 'StructVariant', 14: 'Other', 15: 'Char', 16: 'Bytes', 17: 'Option',
         18: 'NewtypeStruct', 19: 'Enum'}


# --- the Rust sources ----------------------------------------------------------------

def rust_unescape(s):
    return re.sub(r'\\(.)', lambda m: {'n': '\n', 't': '\t', '\\': '\\', '"': '"'}[m.group(1)], s)


def check_sources():
    """Each text the expectations use, found verbatim in the Rust sources."""
    error_rs = (SERDE_JSON / "error.rs").read_text()
    de_rs = (SERDE_JSON / "de.rs").read_text()
    cores = sorted(Path.home().glob(".cargo/registry/src/" + SERDE_CORE_GLOB))
    if not cores:
        raise SystemExit("serde_core 1.0.229 de/mod.rs not found")
    core = cores[0].read_text()
    bad = []
    # ErrorCode Display (error.rs 349-386)
    found = dict(re.findall(r'ErrorCode::(\w+) => \{?\s*f\.write_str\("((?:[^"\\]|\\.)*)"\)', error_rs))
    for name, text in so.TEXT.items():
        if rust_unescape(found.get(name, '')) != text:
            bad.append(f"error.rs ErrorCode::{name}: {found.get(name)!r} vs oracle {text!r}")
    if list(found) != so.CODES:
        bad.append(f"error.rs ErrorCode order {list(found)} differs from the oracle's")
    needles = [
        (error_rs, '"{} at line {} column {}",'),
        (error_rs, 'if self.line == 0 {\n            Display::fmt(&self.code, f)'),
        (error_rs, '"invalid type: {}, expected {}",'),
        (error_rs, '"invalid value: {}, expected {}",'),
        (error_rs, 'de::Unexpected::Unit => formatter.write_str("null"),'),
        (error_rs, '"floating point `{}`",\n                zmij::Buffer::new().format(value),'),
        (error_rs, 'unexp => Display::fmt(&unexp, formatter),'),
        (error_rs, 'let (line, column) = parse_line_col(&mut msg).unwrap_or((0, 0));'),
        (error_rs, 'let start_of_suffix = match msg.rfind(" at line ") {'),
        (error_rs, 'let start_of_line = start_of_suffix + " at line ".len();'),
        (error_rs, 'while starts_with_digit(&msg[end_of_line..]) {'),
        (error_rs, 'if !msg[end_of_line..].starts_with(" column ") {'),
        (error_rs, 'let start_of_column = end_of_line + " column ".len();'),
        (error_rs, 'if end_of_column < msg.len() {\n        return None;'),
        (error_rs, 'let line = match usize::from_str(&msg[start_of_line..end_of_line]) {'),
        (error_rs, 'let column = match usize::from_str(&msg[start_of_column..end_of_column]) {'),
        (error_rs, 'msg.truncate(start_of_suffix);'),
        (error_rs, "Some(&byte) => byte >= b'0' && byte <= b'9',"),
        (error_rs, 'if self.err.line == 0 {\n            f(self.err.code)'),
        (de_rs, 'Unexpected::Other("number")'),
        (core, 'Error::custom(format_args!("invalid length {}, expected {}", len, exp))'),
        (core, '"unknown variant `{}`, there are no variants",'),
        (core, '"unknown variant `{}`, expected {}",'),
        (core, '"unknown field `{}`, there are no fields",'),
        (core, '"unknown field `{}`, expected {}",'),
        (core, 'Error::custom(format_args!("missing field `{}`", field))'),
        (core, 'Error::custom(format_args!("duplicate field `{}`", field))'),
        (core, 'Bool(b) => write!(formatter, "boolean `{}`", b),'),
        (core, 'Unsigned(i) => write!(formatter, "integer `{}`", i),'),
        (core, 'Signed(i) => write!(formatter, "integer `{}`", i),'),
        (core, 'Char(c) => write!(formatter, "character `{}`", c),'),
        (core, 'Str(s) => write!(formatter, "string {:?}", s),'),
        (core, 'Bytes(_) => formatter.write_str("byte array"),'),
        (core, 'Option => formatter.write_str("Option value"),'),
        (core, 'NewtypeStruct => formatter.write_str("newtype struct"),'),
        (core, 'Seq => formatter.write_str("sequence"),'),
        (core, 'Map => formatter.write_str("map"),'),
        (core, 'Enum => formatter.write_str("enum"),'),
        (core, 'UnitVariant => formatter.write_str("unit variant"),'),
        (core, 'NewtypeVariant => formatter.write_str("newtype variant"),'),
        (core, 'TupleVariant => formatter.write_str("tuple variant"),'),
        (core, 'StructVariant => formatter.write_str("struct variant"),'),
        (core, 'Other(other) => formatter.write_str(other),'),
        (core, '1 => write!(formatter, "`{}`", self.names[0]),'),
        (core, '2 => write!(formatter, "`{}` or `{}`", self.names[0], self.names[1]),'),
        (core, 'tri!(formatter.write_str("one of "));'),
        (core, 'tri!(formatter.write_str(", "));'),
        (core, 'tri!(write!(formatter, "`{}`", alt));'),
    ]
    for text, needle in needles:
        if needle not in text:
            bad.append(f"not found verbatim: {needle!r}")
    # the oracle's words against the Display arms above
    words = {'Seq': 'sequence', 'Map': 'map', 'UnitVariant': 'unit variant',
             'NewtypeVariant': 'newtype variant', 'TupleVariant': 'tuple variant',
             'StructVariant': 'struct variant', 'Bytes': 'byte array', 'Option': 'Option value',
             'NewtypeStruct': 'newtype struct', 'Enum': 'enum', 'Unit': 'null'}
    for k, w in words.items():
        if so.Unexpected(k).display() != w:
            bad.append(f"oracle Unexpected({k}) = {so.Unexpected(k).display()!r}, Rust {w!r}")
    if so.Unexpected('Bool', True).display() != 'boolean `true`' or \
            so.Unexpected('Bool', False).display() != 'boolean `false`':
        bad.append("oracle Bool display")
    if so.Unexpected('Other', 'number').display() != 'number':
        bad.append("oracle Other display")
    return bad, cores[0]


# --- expectations ----------------------------------------------------------------------

class Expect:
    def __init__(self):
        self.model = rdm.Model()

    @staticmethod
    def utf8(b):
        try:
            return b.decode('utf-8')
        except UnicodeDecodeError:
            return None

    def debug_str(self, s):
        ascii_form = so.rust_debug_str(s)
        if ascii_form is not None:
            return ascii_form
        return rdm.str_debug_simple(self.model, s)

    def unexpected(self, kind, bits, text, alone):
        """JsonUnexpected Display, or None when json_message refuses."""
        name = KINDS.get(kind)
        if name is None:
            return None
        if name == 'Bool':
            if bits > 1:
                return None
            return so.Unexpected('Bool', bits == 1).display()
        if name == 'Unsigned':
            return so.Unexpected('Unsigned', bits).display()
        if name == 'Signed':
            return so.Unexpected('Signed', bits - 2**64 if bits >= 2**63 else bits).display()
        if name == 'Float':
            if (bits >> 52) & 0x7FF == 0x7FF:
                return None
            return so.Unexpected('Float', struct.unpack('<d', struct.pack('<Q', bits))[0]).display()
        if name == 'Str':
            s = self.utf8(text)
            if s is None:
                return None
            try:
                return so.Unexpected('Str', s).display()
            except so.NonAscii:
                return 'string ' + self.debug_str(s)
        if name == 'Other':
            s = self.utf8(text)
            if s is None or (alone and s == ''):
                return None
            return so.Unexpected('Other', s).display()
        if name == 'Number':
            return so.Unexpected('Other', 'number').display()
        if name == 'Char':
            if not rdm.is_scalar(bits):
                return None
            return 'character `%s`' % chr(bits)
        return so.Unexpected(name).display()

    def invalid(self, which, kind, bits, text, expected):
        u = self.unexpected(kind, bits, text, alone=False)
        e = self.utf8(expected)
        if u is None or e is None:
            return None
        mine = 'invalid %s: %s, expected %s' % (which, u, e)
        # cross-check with the oracle's own builders where they apply
        try:
            unexp = self.oracle_unexpected(kind, bits, text)
            if unexp is not None:
                fn = so.invalid_type if which == 'type' else so.invalid_value
                theirs = fn(unexp, e).msg
                assert theirs == mine, (theirs, mine)
        except so.NonAscii:
            pass
        return mine

    def oracle_unexpected(self, kind, bits, text):
        name = KINDS[kind]
        if name in ('Char',):
            return None
        if name == 'Bool':
            return so.Unexpected('Bool', bits == 1)
        if name == 'Unsigned':
            return so.Unexpected('Unsigned', bits)
        if name == 'Signed':
            return so.Unexpected('Signed', bits - 2**64 if bits >= 2**63 else bits)
        if name == 'Float':
            return so.Unexpected('Float', struct.unpack('<d', struct.pack('<Q', bits))[0])
        if name in ('Str', 'Other'):
            return so.Unexpected(name, text.decode('utf-8'))
        if name == 'Number':
            return so.Unexpected('Other', 'number')
        return so.Unexpected(name)

    def names(self, raw):
        s = self.utf8(raw)
        if s is None:
            return None
        return s.split('\0') if s != '' else []

    def position(self, data, index):
        i = min(index, len(data))
        return so.De(data).position_of_index(i)

    def suffix(self, data, index):
        line, col = self.position(data, index)
        return ' at line %d column %d' % (line, col)


def usize_from_str(digits):
    """Rust `usize::from_str` (64-bit) on an ASCII digit run."""
    if digits == b'':
        return None
    v = int(digits)
    return v if v <= U64 else None


def parse_line_col(msg):
    """error.rs 518-540 on the bytes of a String: (truncated msg, line, column) or None."""
    start_of_suffix = msg.rfind(b' at line ')
    if start_of_suffix < 0:
        return None
    start_of_line = start_of_suffix + len(b' at line ')
    end_of_line = start_of_line
    while msg[end_of_line:end_of_line + 1].isdigit():
        end_of_line += 1
    if not msg[end_of_line:].startswith(b' column '):
        return None
    start_of_column = end_of_line + len(b' column ')
    end_of_column = start_of_column
    while msg[end_of_column:end_of_column + 1].isdigit():
        end_of_column += 1
    if end_of_column < len(msg):
        return None
    line = usize_from_str(msg[start_of_line:end_of_line])
    if line is None:
        return None
    column = usize_from_str(msg[start_of_column:end_of_column])
    if column is None:
        return None
    return msg[:start_of_suffix], line, column


def custom_expected(ex, msg, data, index):
    """Display of make_error(msg) after fix_position at `index` (error.rs 336-345, 404-416)."""
    if ex.utf8(msg) is None:
        return None
    parsed = parse_line_col(msg)
    if parsed is None:
        text, line, column = msg, 0, 0
    else:
        text, line, column = parsed
    if line == 0:   # fix_position: a line-0 error takes the position of `index`
        line, column = ex.position(data, index)
    return text + b' at line %d column %d' % (line, column)


# --- records ---------------------------------------------------------------------------

def u(v, w):
    return v.to_bytes(w, 'big')


def t(b):
    assert len(b) <= TEXT_MAX, len(b)
    return u(len(b), 2) + bytes(b)


class Corpus:
    def __init__(self, ex):
        self.ex = ex
        self.records = []
        self.expected = []   # (kind, expected bytes or None, cap, at) or ('lines', (l, c))
        self.labels = []
        self.groups = {}

    def add(self, group, record, exp, cap, at, label):
        self.records.append(record)
        self.expected.append(('w', exp, cap, at))
        self.labels.append(f"{group}: {label} cap={cap} at={at}")
        self.groups[group] = self.groups.get(group, 0) + 1

    def caps(self, exp, at, fit):
        """(cap, at) pairs: one roomy buffer, or every capacity around the size."""
        n = len(exp) if exp is not None else 8
        if not fit:
            return [(min(OUT_MAX, n + at + 3), at)]
        pairs = []
        for cap in range(0, n + 3):
            for a in sorted({0, 1, 2, cap, cap + 1}):
                pairs.append((cap, a))
        return pairs

    # each function
    def code(self, code, fit=False, at=0):
        exp = so.TEXT[so.CODES[code - 32]].encode() if 32 <= code <= 54 else None
        for cap, a in self.caps(exp, at, fit):
            self.add('code_text', b'c' + u(code, 1) + u(cap, 2) + u(a, 2), exp, cap, a, f"code={code}")

    def lines(self, data, index):
        self.records.append(b'l' + u(index, 8) + t(data))
        self.expected.append(('l', self.ex.position(data, index)))
        self.labels.append(f"lines: data={data[:40]!r} index={index}")
        self.groups['line_of/column_of'] = self.groups.get('line_of/column_of', 0) + 1

    def position(self, data, index, fit=False, at=0):
        exp = self.ex.suffix(data, index).encode()
        for cap, a in self.caps(exp, at, fit):
            self.add('put_position', b'p' + u(index, 8) + u(cap, 2) + u(a, 2) + t(data), exp, cap, a,
                     f"data={data[:40]!r} index={index}")

    def syntax(self, code, data, index, fit=False, at=0):
        exp = None
        if 32 <= code <= 54:
            exp = (so.TEXT[so.CODES[code - 32]] + self.ex.suffix(data, index)).encode()
            # the oracle's own Display of the same error
            d = so.De(data)
            assert d.at(so.CODES[code - 32], min(index, len(data))).display().encode() == exp
        for cap, a in self.caps(exp, at, fit):
            self.add('syntax_message', b's' + u(code, 1) + u(index, 8) + u(cap, 2) + u(a, 2) + t(data),
                     exp, cap, a, f"code={code} data={data[:40]!r} index={index}")

    def text(self, text, fit=False, at=0):
        exp = bytes(text) if text else None
        for cap, a in self.caps(exp, at, fit):
            self.add('put_text', b't' + u(cap, 2) + u(a, 2) + t(text), exp, cap, a, f"text={text[:40]!r}")

    def u64(self, v, fit=False, at=0):
        exp = str(v).encode()
        for cap, a in self.caps(exp, at, fit):
            self.add('put_u64', b'u' + u(cap, 2) + u(a, 2) + u(v, 8), exp, cap, a, f"v={v}")

    def i64(self, v, fit=False, at=0):
        exp = str(v).encode()
        for cap, a in self.caps(exp, at, fit):
            self.add('put_i64', b'i' + u(cap, 2) + u(a, 2) + u(v & U64, 8), exp, cap, a, f"v={v}")

    def unexpected(self, kind, bits, text, fit=False, at=0):
        e = self.ex.unexpected(kind, bits, text, alone=True)
        exp = e.encode() if e is not None else None
        for cap, a in self.caps(exp, at, fit):
            self.add('put_unexpected', b'x' + u(kind, 1) + u(bits, 8) + u(cap, 2) + u(a, 2) + t(text),
                     exp, cap, a, f"kind={kind} bits={bits:#x} text={text[:40]!r}")

    def invalid(self, which, kind, bits, text, expected, fit=False, at=0):
        e = self.ex.invalid(which, kind, bits, text, expected)
        exp = e.encode() if e is not None else None
        op = b'T' if which == 'type' else b'V'
        for cap, a in self.caps(exp, at, fit):
            self.add('invalid_' + which, op + u(kind, 1) + u(bits, 8) + u(cap, 2) + u(a, 2) + t(text)
                     + t(expected), exp, cap, a,
                     f"kind={kind} bits={bits:#x} text={text[:30]!r} expected={expected[:30]!r}")

    def length(self, n, expected, fit=False, at=0):
        e = self.ex.utf8(expected)
        exp = so.invalid_length(n, e).msg.encode() if e is not None else None
        for cap, a in self.caps(exp, at, fit):
            self.add('invalid_length', b'n' + u(n, 8) + u(cap, 2) + u(a, 2) + t(expected), exp, cap, a,
                     f"len={n} expected={expected[:40]!r}")

    def field(self, which, field, fit=False, at=0):
        f = self.ex.utf8(field)
        fn = so.missing_field if which == 'missing' else so.duplicate_field
        exp = fn(f).msg.encode() if f is not None else None
        op = b'm' if which == 'missing' else b'd'
        for cap, a in self.caps(exp, at, fit):
            self.add(which + '_field', op + u(cap, 2) + u(a, 2) + t(field), exp, cap, a,
                     f"field={field[:40]!r}")

    def one_of(self, names, fit=False, at=0):
        ns = self.ex.names(names)
        exp = so.one_of(ns).encode() if ns else None
        for cap, a in self.caps(exp, at, fit):
            self.add('one_of', b'o' + u(cap, 2) + u(a, 2) + t(names), exp, cap, a, f"names={names[:40]!r}")

    def unknown(self, which, name, names, fit=False, at=0):
        nm = self.ex.utf8(name)
        ns = self.ex.names(names)
        exp = None
        if nm is not None and ns is not None:
            fn = so.unknown_field if which == 'field' else so.unknown_variant
            exp = fn(nm, ns).msg.encode()
        op = b'f' if which == 'field' else b'v'
        for cap, a in self.caps(exp, at, fit):
            self.add('unknown_' + which, op + u(cap, 2) + u(a, 2) + t(name) + t(names), exp, cap, a,
                     f"name={name[:30]!r} names={names[:30]!r}")

    def custom(self, msg, data, index, fit=False, at=0):
        exp = custom_expected(self.ex, msg, data, index)
        for cap, a in self.caps(exp, at, fit):
            self.add('custom_message', b'M' + u(index, 8) + u(cap, 2) + u(a, 2) + t(msg) + t(data), exp,
                     cap, a, f"msg={msg[:50]!r} data={data[:20]!r} index={index}")


def bits_of(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def enc(c):
    return chr(c).encode('utf-8')


ESCAPE_KINDS = [0x22, 0x5C, 0x0A, 0x09, 0x0D, 0x00, 0x01, 0x1F, 0x7F, 0x27, 0x20, 0x7E, 0x60,
                0x80, 0x85, 0x9F, 0xA0, 0xAD, 0xE9, 0x300, 0x378, 0x600, 0x115F, 0x1680, 0x200B,
                0x200D, 0x2028, 0x2029, 0x3000, 0x3164, 0xE000, 0xF8FF, 0xFE00, 0xFEFF, 0xFF9E,
                0xFFFD, 0xFFFE, 0xFFFF, 0x10000, 0x1F600, 0x20000, 0x3347A, 0xE0001, 0xE0100,
                0xF0000, 0x10FFFF, 0x6587]

MALFORMED = [b"\x80", b"\xc0\x80", b"\xc2", b"\xe0\x80\x80", b"\xed\xa0\x80", b"\xf0\x80\x80\x80",
             b"\xf4\x90\x80\x80", b"\xf5\x80\x80\x80", b"\xff", b"\xfe", b"a\xc3", b"\xc3(", b"ok\xe2\x82"]

STRINGS = [b"", b"a", b"hello", b'a"b', b"a\\b", b"line\nbreak", b"tab\there", b"cr\rlf", b"nul\x00",
           b"\x01\x1f\x7f", b"'single'", b"`tick`", "é".encode(), "名前".encode(), "😀".encode(),
           "a\u0301".encode(), "\u200b\u00ad".encode(), "\U0010FFFF".encode(),
           b"x at line 1 column 2", b"{\"key\": 1}"]


def float_corpus(rng, n_random):
    vals = [0.0, -0.0, 5e-324, -5e-324, 2.2250738585072014e-308, 2.225073858507201e-308,
            1.7976931348623157e308, -1.7976931348623157e308, 1.0, -1.0, 1.5, 0.1, 0.3, 100.0, 1e15,
            1e16, 1e-5, 1e-6, 1e-7, 123456789012345680.0, 9007199254740993.0, 4.35, math.pi]
    bits = [bits_of(v) for v in vals]
    for v in (1e15, 1e16, 1e-5, 1e-6, 1e17, 1e-4):
        b = bits_of(v)
        bits += [b - 2, b - 1, b + 1, b + 2]
    bits += [1, 2, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x7FEFFFFFFFFFFFFF,
             0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001,
             0xFFFFFFFFFFFFFFFF, 0x8000000000000001]
    for _ in range(n_random):
        b = rng.getrandbits(64)
        if (b >> 52) & 0x7FF == 0x7FF:
            b ^= 1 << 62
        bits.append(b)
    return bits


def position_texts(rng):
    texts = [b"", b"\n", b"\r", b"\r\n", b"\n\n", b"a", b"ab\ncd", b"a\nb\r\nc\rd\n\n", b"\r\r\n\n\r",
             b"[1,\n 2,\r\n 3\r]", "é\nü\n😀".encode(), b"\n" * 40, b"x" * 50 + b"\n" + b"y" * 50]
    for _ in range(40):
        n = rng.randint(0, 60)
        texts.append(bytes(rng.choice(b"\n\r ab{}\"\\\xc3\xa9") for _ in range(n)))
    return texts


def custom_messages():
    bases = [b"", b"bad", b"invalid type: integer `5`, expected a string", "名前".encode(),
             b"oops at line ", b"x column 5"]
    suffixes = [b"", b" at line 1 column 2", b" at line 0 column 5", b" at line 0 column 0",
                b" at line 007 column 0008", b" at line 000 column 9", b" at line  column 5",
                b" at line 5 column ", b" at line  column ", b" at line 18446744073709551615 column 1",
                b" at line 18446744073709551616 column 1", b" at line 1 column 18446744073709551615",
                b" at line 1 column 99999999999999999999", b" at line 99999999999999999999 column 1",
                b" at line 000000000000000000000000001 column 00000000000000000000000000",
                b" at line 1 column 2x", b" at line 1 column 2 ", b" at line 1column 2",
                b"at line 1 column 2", b" at line 1 column 2\n", b" at line 1  column 2",
                b" at line 1 column 2 at line 3 column 4", b" at line 1 column 2 at line x column 4",
                b" at line 3 column 4 at line 0 column 1", " at line 1 column ١".encode(),
                b" at line -1 column 2", b" at line +1 column 2", b" AT LINE 1 COLUMN 2",
                b" at  line 1 column 2", b" at line 4 column 5 trailing", b" at line 12 column 34"]
    msgs = []
    for b in bases:
        for s in suffixes:
            msgs.append(b + s)
    msgs += [b" at line 1 column 2", b"at line 1 column 2", b" at line ", b" column 1",
             b"a\xff at line 1 column 2", b"\xc3"]
    return msgs


def build_corpus(ex, seed, n_float, n_random):
    rng = random.Random(seed)
    c = Corpus(ex)
    # code texts: every u8, then fits for the 23 codes
    for code in range(256):
        c.code(code)
        c.code(code, at=3)
    for code in range(32, 55):
        c.code(code, fit=True)
    # positions: every index 0..len+3 and far beyond
    texts = position_texts(rng)
    for data in texts:
        for index in list(range(0, len(data) + 4)) + [2**32, 2**63, U64]:
            c.lines(data, index)
            c.position(data, index)
    for data in texts[:12]:
        for index in (0, len(data) // 2, len(data), len(data) + 7):
            c.position(data, index, fit=True)
    # syntax messages: every code at a few indices, invalid codes, fits
    for code in list(range(28, 60)) + [0, 255]:
        for data in texts[:13]:
            for index in sorted({0, len(data) // 2, len(data), len(data) + 1}):
                c.syntax(code, data, index)
    for code in (32, 46, 52, 54):
        c.syntax(code, b"[1,\n 2\r\n", 5, fit=True)
    # put_text
    for s in STRINGS + MALFORMED + [b"\xff\xfe", bytes(range(256)), b"z" * 4096]:
        c.text(s)
        c.text(s, at=5)
    for s in STRINGS + [b"\x00", b"abc"]:
        c.text(s, fit=True)
    # integers
    u64s = [0, 1, 9, 10, 11, 99, 100, 2**32 - 1, 2**32, 2**63 - 1, 2**63, 2**64 - 2, U64]
    for k in range(1, 20):
        u64s += [10**k - 1, 10**k, 10**k + 1]
    u64s += [rng.getrandbits(rng.randint(1, 64)) for _ in range(n_random)]
    for v in u64s:
        c.u64(v)
    i64s = [0, 1, -1, 9, -9, 10, -10, 2**63 - 1, -2**63, -2**63 + 1, 2**31, -2**31]
    for k in range(1, 19):
        i64s += [10**k - 1, 10**k, -(10**k), -(10**k) + 1, -(10**k) - 1]
    i64s += [rng.getrandbits(64) - 2**63 for _ in range(n_random)]
    for v in i64s:
        c.i64(v)
    for v in (0, 7, 10, 12345, U64, 10**19, 10**19 - 1):
        c.u64(v, fit=True)
    for v in (0, -1, -7, -10, 12345, -2**63, 2**63 - 1, -(10**18)):
        c.i64(v, fit=True)
    # Unexpected: every kind with edge payloads
    edge_bits = [0, 1, 2, 9, 10, 2**63 - 1, 2**63, U64, 0x41, 0x60, 0x0A]
    for kind in range(0, 25):
        for b in edge_bits:
            c.unexpected(kind, b, b"payload")
        for s in STRINGS + MALFORMED:
            c.unexpected(kind, 0, s)
    for b in float_corpus(rng, n_float):
        c.unexpected(4, b, b"")
    for ch in [0, 9, 10, 0x1F, 0x41, 0x60, 0x7F, 0x80, 0xE9, 0x7FF, 0x800, 0xD7FF, 0xD800, 0xDBFF,
               0xDC00, 0xDFFF, 0xE000, 0xFFFF, 0x10000, 0x1F600, 0x10FFFF, 0x110000, 0x7FFFFFFF,
               2**32 + 0x41, U64]:
        c.unexpected(15, ch, b"")
    for ch in [rng.randint(0, 0x10FFFF) for _ in range(500)]:
        c.unexpected(15, ch, b"")
    for cp in ESCAPE_KINDS:
        e = enc(cp)
        c.unexpected(5, 0, e)
        c.unexpected(5, 0, b"ab" + e + b"cd" + e)
        c.unexpected(14, 0, e)
    for _ in range(n_random):
        n = rng.randint(0, 30)
        s = ''.join(chr(rng.choice(ESCAPE_KINDS + list(range(0x20, 0x7F)))) for _ in range(n))
        c.unexpected(5, 0, s.encode())
    c.unexpected(5, 0, b"\x01" * 4096)   # the 6x expansion
    c.unexpected(5, 0, "\U0010FFFF".encode() * 1024)
    c.unexpected(14, 0, b"o" * 4096)
    fit_cases = [(1, 0, b""), (1, 1, b""), (2, 0, b""), (2, U64, b""), (3, 2**63, b""), (3, 5, b""),
                 (4, bits_of(-1.7976931348623157e308), b""), (4, bits_of(1e16), b""), (5, 0, b'a"b\n'),
                 (5, 0, "é\u200b".encode()), (6, 0, b""), (13, 0, b""), (14, 0, b"number x"),
                 (15, 0x1F600, b""), (15, 0x41, b""), (17, 0, b"")]
    for kind, b, s in fit_cases:
        c.unexpected(kind, b, s, fit=True)
    # invalid_type / invalid_value
    expecteds = [b"u64", b"a string", b"struct Foo", b"struct variant Animal::Cat with 2 elements", b"",
                 "名前".encode(), b"\xc3", b"x at line 1 column 2"]
    for which in ('type', 'value'):
        for kind in range(0, 21):
            for b in (0, 1, 2, U64, bits_of(1.5), 0x7FF0000000000000, 0xD800, 0x41):
                for e in expecteds[:5]:
                    c.invalid(which, kind, b, b"text", e)
            for s in (b"", b"x", b'q"uote', "é".encode(), b"\xc3"):
                for e in expecteds:
                    c.invalid(which, kind, 0, s, e)
        for kind, b, s in fit_cases + [(14, 0, b"")]:
            c.invalid(which, kind, b, s, b"a string", fit=True)
    # invalid_length
    for n in [0, 1, 2, 9, 10, 99, 2**32, 2**63, U64] + [rng.getrandbits(64) for _ in range(50)]:
        for e in expecteds:
            c.length(n, e)
    c.length(3, b"a tuple of size 2", fit=True)
    c.length(U64, b"", fit=True)
    # missing / duplicate
    fields = STRINGS + MALFORMED + ["\u0000".encode(), b"`", "フィールド".encode(), b"f" * 4000]
    for which in ('missing', 'duplicate'):
        for f in fields:
            c.field(which, f)
            c.field(which, f, at=2)
        for f in (b"", b"id", "é".encode()):
            c.field(which, f, fit=True)
    # one_of and unknown_field / unknown_variant
    lists = [b"", b"a", b"a\x00b", b"a\x00b\x00c", b"a\x00b\x00c\x00d\x00e\x00f", b"\x00", b"\x00\x00",
             b"a\x00", b"\x00a", b"\x00\x00\x00", b"id\x00name\x00", "名\x00前".encode(),
             "é\x00ü\x00😀\x00x".encode(), b"\xc3\x00a", b"a\x00\xff",
             b"\x00".join(b"n%d" % i for i in range(100)), b"\x00" * 1000, b"x" * 4000]
    for _ in range(n_random // 4):
        k = rng.randint(1, 12)
        lists.append(b"\x00".join(rng.choice(STRINGS[1:8] + [b"id", "名前".encode()]).replace(b"\x00", b"")
                                  for _ in range(k)))
    for names in lists:
        c.one_of(names)
        c.one_of(names, at=1)
        for name in (b"x", b"", "名前".encode(), b"\xc3", b"a`b"):
            c.unknown('field', name, names)
            c.unknown('variant', name, names)
    for names in (b"a", b"a\x00b", b"a\x00b\x00c", b"\x00\x00"):
        c.one_of(names, fit=True)
        c.unknown('field', b"x", names, fit=True)
        c.unknown('variant', b"Dog", names, fit=True)
    c.unknown('field', b"x", b"", fit=True)
    c.unknown('variant', b"Dog", b"", fit=True)
    # custom messages
    datas = [b"", b"[1,\n2]", b"\n\n\n", b"abc"]
    for msg in custom_messages():
        for data in datas:
            for index in sorted({0, len(data), len(data) + 5}):
                c.custom(msg, data, index)
    for msg in (b"bad", b"bad at line 3 column 4", b"bad at line 0 column 4",
                b"bad at line 00012 column 0003", "名前 at line 1 column 1".encode()):
        c.custom(msg, b"ab\ncd", 4, fit=True)
    c.custom(b"m" * 4096, b"\n" * 4096, 4096)
    return c


# --- running and comparing --------------------------------------------------------------

def run_native(binary, records, chunk=20000):
    lines = []
    for i in range(0, len(records), chunk):
        part = records[i:i + chunk]
        r = subprocess.run([binary], input=b"".join(part), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if r.returncode != 0:
            sys.stderr.write(r.stderr.decode("utf-8", "replace"))
            raise SystemExit(f"driver failed with status {r.returncode} in chunk {i // chunk}")
        out = r.stdout.decode("ascii").split("\n")
        if out and out[-1] == "":
            out.pop()
        if len(out) != len(part):
            raise SystemExit(f"driver printed {len(out)} lines for {len(part)} records")
        lines.extend(out)
    return lines


def judge(exp, line, stats):
    """None when the driver line matches the expectation, else a description."""
    if exp[0] == 'l':
        want = '%d %d' % exp[1]
        return None if line == want else f"expected {want!r}, got {line!r}"
    _, text, cap, at = exp
    parts = line.split(' ', 1)
    r = int(parts[0])
    out = bytes.fromhex(parts[1] if len(parts) > 1 else '')
    if len(out) != cap:
        return f"buffer of {len(out)} bytes, expected {cap}"
    if text is None or at > cap:
        stats['refused'] += 1
        if r != 0:
            return f"expected a refusal, got {r}"
        if out != b'\xff' * cap:
            return "refused but wrote into the buffer"
        return None
    if cap - at >= len(text):
        stats['written'] += 1
        if r != at + len(text):
            return f"expected result {at + len(text)}, got {r}"
        if out[:at] != b'\xff' * at or out[r:] != b'\xff' * (cap - r):
            return "wrote outside the returned range"
        if out[at:r] != text:
            return f"text differs: expected {text[:120]!r}, got {out[at:r][:120]!r}"
        return None
    stats['no room'] += 1
    if r != 0:
        return f"expected 0 for lack of room, got {r}"
    if out[:at] != b'\xff' * at:
        return "wrote before at"
    region = out[at:]
    m = 0
    while m < len(region) and m < len(text) and region[m] == text[m]:
        m += 1
    if region[m:] != b'\xff' * (len(region) - m):
        return f"wrote something that is not a prefix of the text: {region[:80]!r}"
    if m > 0:
        stats['partial prefix'] += 1
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--seed", type=int, default=482)
    parser.add_argument("--floats", type=int, default=4000, help="random finite float bit patterns")
    parser.add_argument("--random", type=int, default=2000, help="random integers, strings and lists")
    args = parser.parse_args()

    bad, core_path = check_sources()
    print(f"sources: {len(so.TEXT)} ErrorCode texts and 48 fragments checked verbatim in error.rs, de.rs "
          f"and {core_path}: {len(bad)} problems", flush=True)
    for b in bad:
        print("  " + b, file=sys.stderr)
    if bad:
        raise SystemExit(1)

    kamotsu = args.kamotsu.resolve(strict=True)
    env = dict(os.environ, XDG_CACHE_HOME=str(HERE / "target" / "xdg-cache"))
    if not args.skip_build:
        t0 = time.time()
        subprocess.run([kamotsu, "--package", HERE, "build"], check=True, env=env)
        print(f"build: {time.time() - t0:.0f} s", flush=True)
    binary = HERE / "target" / "debug" / "message_vectors"

    t0 = time.time()
    ex = Expect()
    corpus = build_corpus(ex, args.seed, args.floats, args.random)
    print("corpus: " + ", ".join(f"{k} {v}" for k, v in corpus.groups.items())
          + f"; {len(corpus.records)} records ({time.time() - t0:.0f} s)", flush=True)

    t0 = time.time()
    got = run_native(binary, corpus.records)
    stats = {'written': 0, 'refused': 0, 'no room': 0, 'partial prefix': 0}
    errors = []
    for label, exp, line in zip(corpus.labels, corpus.expected, got, strict=True):
        why = judge(exp, line, stats)
        if why is not None:
            errors.append((label, why))
    print(f"native: {len(corpus.records)} records, {len(errors)} differences "
          f"({stats['written']} written, {stats['refused']} refused arguments, {stats['no room']} refused "
          f"for room of which {stats['partial prefix']} left a prefix; {time.time() - t0:.0f} s)", flush=True)
    for label, why in errors[:40]:
        print(f"  {label}: {why}", file=sys.stderr)
    if errors:
        raise SystemExit(1)
    print("all agree")


if __name__ == "__main__":
    main()
