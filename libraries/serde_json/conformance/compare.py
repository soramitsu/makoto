"""Differential tests of the Makoto serde_json package.

Runs the `json_vectors` driver (native build and interpreter) over a corpus and
compares every line with what this script derives independently:

* acceptance and decoded values from Python's `json` module, restricted to the
  library's documented profile (see `reference_parse`);
* canonical output from an independent Python implementation of the Kasumi
  canonical rules recorded in ../NOTES.md (`canonical`), for the Kasumi and
  the Niue receipt profiles;
* the compact writer output (`compact`) and the canonical writer mode;
* the exact-object helper (`exact`).

It also checks the known answers taken from the Rust canonical writers' unit
tests and counts every place where Python's default `json.loads` disagrees with
the library, by documented reason.

Run with the frozen compiler: python3.12 -I conformance/compare.py --kamotsu $K
"""
import argparse
import json
import random
import shutil
import struct
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

SERDE_DEPTH = 127
RECEIPT_DEPTH = 64
SAFE = 2**53 - 1


class Reject(Exception):
    pass


class Int:
    __slots__ = ("text",)

    def __init__(self, text):
        self.text = text


class Float:
    __slots__ = ("text",)

    def __init__(self, text):
        self.text = text


class Obj:
    __slots__ = ("pairs",)

    def __init__(self, pairs):
        self.pairs = pairs


def no_constant(name):
    raise Reject("constant " + name)


def container_depth(v):
    """Deepest container nesting, iteratively (no recursion limit)."""
    best = 0
    stack = [(v, 1)]
    while stack:
        x, d = stack.pop()
        if isinstance(x, list):
            best = max(best, d)
            stack.extend((y, d + 1) for y in x)
        elif isinstance(x, Obj):
            best = max(best, d)
            stack.extend((y, d + 1) for _, y in x.pairs)
    return best


def has_lone_surrogate(v):
    stack = [v]
    while stack:
        x = stack.pop()
        if isinstance(x, str):
            if any(0xD800 <= ord(c) <= 0xDFFF for c in x):
                return True
        elif isinstance(x, list):
            stack.extend(x)
        elif isinstance(x, Obj):
            for k, y in x.pairs:
                stack.append(k)
                stack.append(y)
    return False


def reference_parse(doc):
    """The library's acceptance, derived from Python's json.

    Python is stricter than nothing and looser than RFC 8259 in three ways that
    the library (like serde_json) does not follow; each is applied here:
    NaN/Infinity literals are refused, a string holding a lone surrogate after
    unescaping is refused, and nesting deeper than 127 containers is refused.
    The bytes are decoded strictly as UTF-8 first (json.loads(bytes) would
    autodetect UTF-16/32)."""
    try:
        text = doc.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        raise Reject("utf8")
    try:
        v = json.loads(text, object_pairs_hook=Obj, parse_float=Float,
                       parse_int=Int, parse_constant=no_constant)
    except RecursionError:
        raise Reject("recursion")
    except json.JSONDecodeError as e:
        raise Reject("syntax " + e.msg)
    if container_depth(v) > SERDE_DEPTH:
        raise Reject("depth")
    if has_lone_surrogate(v):
        raise Reject("surrogate")
    return v


def python_default_accepts(doc):
    try:
        json.loads(doc.decode("utf-8", errors="strict"))
        return True
    except (UnicodeDecodeError, json.JSONDecodeError, RecursionError, ValueError):
        return False


def deliberate_reason(doc):
    """Why Python's default json.loads accepts a document the library refuses."""
    text = doc.decode("utf-8")
    try:
        json.loads(text, parse_constant=no_constant)
    except Reject:
        return "NaN/Infinity literal"
    v = json.loads(text, object_pairs_hook=Obj, parse_float=Float, parse_int=Int)
    if container_depth(v) > SERDE_DEPTH:
        return "nesting deeper than 127"
    if has_lone_surrogate(v):
        return "lone surrogate escape"
    return "UNEXPLAINED"


# ---- the dump format of the driver ---------------------------------------

def mask(v, text=""):
    """Which typed readers accept the integer: u64, i64, u128, i128. serde's
    typed readers refuse `-0` except i128 (de.rs 517-521: parse_integer makes
    it -0.0; do_deserialize_u128 refuses any minus; "-0".parse::<i128>() is 0)."""
    if text.startswith("-") and v == 0:
        return "0001"
    bits = [0 <= v < 2**64, -2**63 <= v < 2**63, 0 <= v < 2**128, -2**127 <= v < 2**127]
    return "".join("1" if b else "0" for b in bits)


def dump(v):
    out = []
    stack = [v]
    while stack:
        x = stack.pop()
        if isinstance(x, str) and x.startswith("\0raw:"):
            out.append(x[5:])
        elif x is None:
            out.append("z")
        elif x is True:
            out.append("t")
        elif x is False:
            out.append("f")
        elif isinstance(x, Int):
            n = int(x.text)
            if -2**127 <= n < 2**128:
                out.append(f"i{n}/{mask(n, x.text)}")
            else:
                out.append(f"I{x.text}/{mask(n, x.text)}")
        elif isinstance(x, Float):
            out.append(f"n{x.text}/F")
        elif isinstance(x, str):
            out.append("s" + x.encode("utf-8").hex())
        elif isinstance(x, list):
            parts = ["\0raw:["]
            for i, y in enumerate(x):
                if i:
                    parts.append("\0raw:,")
                parts.append(y)
            parts.append("\0raw:]")
            stack.extend(reversed(parts))
        elif isinstance(x, Obj):
            keys = Counter(k for k, _ in x.pairs)
            parts = ["\0raw:{" + ("!" if any(c > 1 for c in keys.values()) else "")]
            for i, (k, y) in enumerate(x.pairs):
                if i:
                    parts.append("\0raw:,")
                parts.append("\0raw:k" + k.encode("utf-8").hex() + ("#" if keys[k] > 1 else "") + ":")
                parts.append(y)
            parts.append("\0raw:}")
            stack.extend(reversed(parts))
        else:
            raise TypeError(x)
    return "".join(out)


# ---- an independent implementation of the canonical rules ----------------

SHORT = {'"': '\\"', "\\": "\\\\", "\b": "\\b", "\t": "\\t", "\n": "\\n", "\f": "\\f", "\r": "\\r"}


def quote(s):
    out = ['"']
    for c in s:
        if c in SHORT:
            out.append(SHORT[c])
        elif ord(c) < 0x20:
            out.append("\\u%04x" % ord(c))
        else:
            out.append(c)
    out.append('"')
    return "".join(out)


def float_text(t):
    """serde_json arbitrary_precision: exponent marker `e`, explicit sign."""
    for i, c in enumerate(t):
        if c in "eE":
            rest = t[i + 1:]
            if rest[:1] not in ("+", "-"):
                rest = "+" + rest
            return t[:i] + "e" + rest
    return t


def canonical(v, receipt):
    """Kasumi canonical JSON (receipt=False) or the Niue receipt profile."""
    out = []
    stack = [(v, 0)]
    while stack:
        x, d = stack.pop()
        if isinstance(x, str) and x.startswith("\0raw:"):
            out.append(x[5:])
            continue
        if receipt and d > RECEIPT_DEPTH:
            raise Reject("receipt depth")
        if x is None:
            out.append("null")
        elif x is True:
            out.append("true")
        elif x is False:
            out.append("false")
        elif isinstance(x, Int):
            if receipt and abs(int(x.text)) > SAFE:
                raise Reject("receipt range")
            out.append("0" if x.text == "-0" else x.text)
        elif isinstance(x, Float):
            if receipt:
                raise Reject("receipt float")
            out.append(float_text(x.text))
        elif isinstance(x, str):
            out.append(quote(x))
        elif isinstance(x, list):
            parts = [("\0raw:[", 0)]
            for i, y in enumerate(x):
                if i:
                    parts.append(("\0raw:,", 0))
                parts.append((y, d + 1))
            parts.append(("\0raw:]", 0))
            stack.extend(reversed(parts))
        elif isinstance(x, Obj):
            keys = [k for k, _ in x.pairs]
            if len(set(keys)) != len(keys):
                raise Reject("duplicate key")
            members = sorted(x.pairs, key=lambda p: p[0].encode("utf-8"))
            parts = [("\0raw:{", 0)]
            for i, (k, y) in enumerate(members):
                if i:
                    parts.append(("\0raw:,", 0))
                parts.append(("\0raw:" + quote(k) + ":", 0))
                parts.append((y, d + 1))
            parts.append(("\0raw:}", 0))
            stack.extend(reversed(parts))
        else:
            raise TypeError(x)
    return "".join(out).encode("utf-8")


def compact(v):
    """The non-canonical writer: source order, integers by value."""
    out = []
    stack = [v]
    while stack:
        x = stack.pop()
        if isinstance(x, str) and x.startswith("\0raw:"):
            out.append(x[5:])
        elif x is None:
            out.append("null")
        elif x is True:
            out.append("true")
        elif x is False:
            out.append("false")
        elif isinstance(x, Int):
            n = int(x.text)
            out.append(str(n) if -2**127 <= n < 2**128 else x.text)
        elif isinstance(x, Float):
            out.append(x.text)
        elif isinstance(x, str):
            out.append(quote(x))
        elif isinstance(x, list):
            parts = ["\0raw:["]
            for i, y in enumerate(x):
                if i:
                    parts.append("\0raw:,")
                parts.append(y)
            parts.append("\0raw:]")
            stack.extend(reversed(parts))
        elif isinstance(x, Obj):
            parts = ["\0raw:{"]
            for i, (k, y) in enumerate(x.pairs):
                if i:
                    parts.append("\0raw:,")
                parts.append("\0raw:" + quote(k) + ":")
                parts.append(y)
            parts.append("\0raw:}")
            stack.extend(reversed(parts))
    return "".join(out).encode("utf-8")


def walk_ordered(items):
    """The canonical writer mode's first refusal in document order: 15 for a
    repeated key, 22 for a key out of order, 24 for a float whose text is not
    canonical; keys are checked as they are written, before their values."""
    prev = None
    for tag, x in items:
        if tag == "key":
            kb = x.encode("utf-8")
            if prev is not None:
                if kb == prev:
                    return 15
                if kb < prev:
                    return 22
            prev = kb
        else:
            r = writer_refusal_value(x)
            if r is not None:
                return r
    return None


def writer_refusal_value(x):
    if isinstance(x, Float):
        return 24 if float_text(x.text) != x.text else None
    if isinstance(x, list):
        for y in x:
            r = writer_refusal_value(y)
            if r is not None:
                return r
        return None
    if isinstance(x, Obj):
        items = []
        for k, y in x.pairs:
            items.append(("key", k))
            items.append(("value", y))
        return walk_ordered(items)
    return None


def exact(v, names):
    if not isinstance(v, Obj):
        return "err"
    listed = names.split(b"\0") if names else []
    if len(listed) > 64:
        return "err 23"
    seen = set()
    for k, _ in v.pairs:
        kb = k.encode("utf-8")
        if kb not in listed:
            return "err 16"
        i = listed.index(kb)
        if i in seen:
            return "err 15"
        seen.add(i)
    m = sum(1 << i for i in seen)
    first = listed[0] if listed else b""
    present = any(k.encode("utf-8") == first for k, _ in v.pairs)
    return f"ok {m} " + ("p" if present else "e17")


# ---- the corpus -----------------------------------------------------------

def handwritten():
    """(name, document) pairs: RFC 8259 examples, JSONTestSuite-style y_/n_
    cases written for this harness, boundaries and the Rust known answers."""
    y = {
        # RFC 8259 §13.
        "rfc8259 image": b'{"Image":{"Width":800,"Height":600,"Title":"View from 15th Floor",'
                         b'"Thumbnail":{"Url":"http://www.example.com/image/481989943",'
                         b'"Height":125,"Width":100},"Animated":false,"IDs":[116,943,234,38793]}}',
        "rfc8259 array": b'[{"precision":"zip","Latitude":37.7668,"Longitude":-122.3959,'
                         b'"Address":"","City":"SAN FRANCISCO","State":"CA","Zip":"94107",'
                         b'"Country":"US"},{"precision":"zip","Latitude":37.371991,'
                         b'"Longitude":-122.026020,"Address":"","City":"SUNNYVALE","State":"CA",'
                         b'"Zip":"94085","Country":"US"}]',
        "rfc8259 scalars": b'"Hello world!"', "rfc8259 number": b"42", "rfc8259 true": b"true",
        "y_array_empty": b"[]", "y_array_empty-string": b'[""]', "y_array_false": b"[false]",
        "y_array_heterogeneous": b'[null, 1, "1", {}]', "y_array_with_leading_space": b" [1]",
        "y_array_with_several_null": b"[1,null,null,null,2]", "y_array_with_trailing_space": b"[2] ",
        "y_array_arraysWithSpaces": b"[[]   ]", "y_array_ending_with_newline": b'["a"]\n',
        "y_number": b"[123e65]", "y_number_0e+1": b"[0e+1]", "y_number_0e1": b"[0e1]",
        "y_number_after_space": b"[ 4]", "y_number_double_close_to_zero": b"[-0.000000000000000000000000000000000000000000000000000000000000000000000000000001]",
        "y_number_int_with_exp": b"[20e1]", "y_number_minus_zero": b"[-0]", "y_number_negative_int": b"[-123]",
        "y_number_negative_one": b"[-1]", "y_number_negative_zero": b"[-0]", "y_number_real_capital_e": b"[1E22]",
        "y_number_real_capital_e_neg_exp": b"[1E-2]", "y_number_real_capital_e_pos_exp": b"[1E+2]",
        "y_number_real_exponent": b"[123e45]", "y_number_real_fraction_exponent": b"[123.456e78]",
        "y_number_real_neg_exp": b"[1e-2]", "y_number_real_pos_exponent": b"[1e+2]",
        "y_number_simple_int": b"[123]", "y_number_simple_real": b"[123.456789]",
        "y_number_huge_exp": b"[0.4e00669999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999969999999006]",
        "y_number_neg_int_huge_exp": b"[-1e+9999]", "y_number_pos_double_huge_exp": b"[1.5e+9999]",
        "y_number_real_underflow": b"[123e-10000000]", "y_number_too_big_neg_int": b"[-123123123123123123123123123123]",
        "y_number_too_big_pos_int": b"[100000000000000000000]", "y_number_very_big_negative_int": b"[-237462374673276894279832749832423479823246327846]",
        "y_object": b'{"asd":"sdf", "dfg":"fgh"}', "y_object_basic": b'{"asd":"sdf"}',
        "y_object_duplicated_key": b'{"a":"b","a":"c"}', "y_object_duplicated_key_and_value": b'{"a":"b","a":"b"}',
        "y_object_empty": b"{}", "y_object_empty_key": b'{"":0}', "y_object_escaped_null_in_key": b'{"foo\\u0000bar": 42}',
        "y_object_extreme_numbers": b'{ "min": -1.0e+28, "max": 1.0e+28 }',
        "y_object_long_strings": b'{"x":[{"id": "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"}], "id": "xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"}',
        "y_object_simple": b'{"a":[]}', "y_object_string_unicode": b'{"title":"\\u041f\\u043e\\u043b\\u0442\\u043e\\u0440\\u0430 \\u0417\\u0435\\u043c\\u043b\\u0435\\u043a\\u043e\\u043f\\u0430" }',
        "y_object_with_newlines": b'{\n"a": "b"\n}',
        "y_string_1_2_3_bytes_UTF-8_sequences": b'["\\u0060\\u012a\\u12AB"]',
        "y_string_accepted_surrogate_pair": b'["\\uD801\\udc37"]',
        "y_string_accepted_surrogate_pairs": b'["\\ud83d\\ude39\\ud83d\\udc8d"]',
        "y_string_allowed_escapes": b'["\\"\\\\\\/\\b\\f\\n\\r\\t"]',
        "y_string_backslash_and_u_escaped_zero": b'["\\\\u0000"]', "y_string_backslash_doublequotes": b'["\\""]',
        "y_string_comments": b'["a/*b*/c/*d//e"]', "y_string_double_escape_a": b'["\\\\a"]',
        "y_string_double_escape_n": b'["\\\\n"]', "y_string_escaped_control_character": b'["\\u0012"]',
        "y_string_escaped_noncharacter": b'["\\uFFFF"]', "y_string_in_array": b'["asd"]',
        "y_string_in_array_with_leading_space": b'[ "asd"]', "y_string_last_surrogates_1_and_2": b'["\\uDBFF\\uDFFF"]',
        "y_string_nbsp_uescaped": b'["new\\u00A0line"]', "y_string_nonCharacterInUTF-8_U+10FFFF": '["\U0010ffff"]'.encode(),
        "y_string_nonCharacterInUTF-8_U+FFFF": '["\uffff"]'.encode(), "y_string_null_escape": b'["\\u0000"]',
        "y_string_one-byte-utf-8": b'["\\u002c"]', "y_string_pi": '["\u03c0"]'.encode(),
        "y_string_reservedCharacterInUTF-8_U+1BFFF": '["\U0001bfff"]'.encode(), "y_string_simple_ascii": b'["asd "]',
        "y_string_space": b'" "', "y_string_surrogates_U+1D11E_MUSICAL_SYMBOL_G_CLEF": b'["\\uD834\\uDd1e"]',
        "y_string_three-byte-utf-8": b'["\\u0821"]', "y_string_two-byte-utf-8": b'["\\u0123"]',
        "y_string_u+2028_line_sep": '["\u2028"]'.encode(), "y_string_u+2029_par_sep": '["\u2029"]'.encode(),
        "y_string_uEscape": b'["\\u0061\\u30af\\u30EA\\u30b9"]', "y_string_uescaped_newline": b'["new\\u000Aline"]',
        "y_string_unescaped_char_delete": b'["\x7f"]', "y_string_unicode": b'["\\uA66D"]',
        "y_string_unicodeEscapedBackslash": b'["\\u005C"]', "y_string_unicode_2": '["\u2342\u3234\u2342"]'.encode(),
        "y_string_unicode_U+10FFFE_nonchar": b'["\\uDBFF\\uDFFE"]', "y_string_unicode_U+1FFFE_nonchar": b'["\\uD83F\\uDFFE"]',
        "y_string_unicode_U+200B_ZERO_WIDTH_SPACE": b'["\\u200B"]', "y_string_unicode_U+2064_invisible_plus": b'["\\u2064"]',
        "y_string_unicode_U+FDD0_nonchar": b'["\\uFDD0"]', "y_string_unicode_U+FFFE_nonchar": b'["\\uFFFE"]',
        "y_string_unicode_escaped_double_quote": b'["\\u0022"]', "y_string_utf8": '["\u20ac\U0001d11e"]'.encode(),
        "y_string_with_del_character": b'["a\x7fa"]',
        "y_structure_lonely_false": b"false", "y_structure_lonely_int": b"42", "y_structure_lonely_negative_real": b"-0.1",
        "y_structure_lonely_null": b"null", "y_structure_lonely_string": b'"asd"', "y_structure_lonely_true": b"true",
        "y_structure_string_empty": b'""', "y_structure_trailing_newline": b'["a"]\n',
        "y_structure_true_in_array": b"[true]", "y_structure_whitespace_array": b" [] ",
        "y_structure_whitespace_all": b"\t\n\r [ \t\n\r 1 \t\n\r , \t\n\r {\t\n\r\"a\"\t\n\r:\t\n\r2\t\n\r} \t\n\r] \t\n\r",
        # Integer boundaries of the typed readers.
        "int 2^63-1": b"9223372036854775807", "int 2^63": b"9223372036854775808",
        "int -2^63": b"-9223372036854775808", "int -2^63-1": b"-9223372036854775809",
        "int 2^64-1": b"18446744073709551615", "int 2^64": b"18446744073709551616",
        "int 2^127-1": b"170141183460469231731687303715884105727", "int 2^127": b"170141183460469231731687303715884105728",
        "int -2^127": b"-170141183460469231731687303715884105728", "int -2^127-1": b"-170141183460469231731687303715884105729",
        "int 2^128-1": b"340282366920938463463374607431768211455", "int 2^128": b"340282366920938463463374607431768211456",
        "int 60 digits": b"123456789012345678901234567890123456789012345678901234567890",
        "int zero": b"0", "int minus zero in object": b'{"a":-0}',
        "int 2^53-1": b'{"n":9007199254740991}', "int -(2^53-1)": b'{"n":-9007199254740991}',
        "int 2^53": b'{"n":9007199254740992}', "int -2^53": b'{"n":-9007199254740992}',
        # Floats and exponent spellings (kept as text; canonical exponent `e±`).
        "float exp forms": b"[1E5,1e5,1E+5,1e-5,1.0,-0.0,0e0,1.5E-0,2.50]",
        # Keys and their order: by decoded UTF-8 bytes, not UTF-16 units.
        "keys utf8 vs utf16 order": '{"\U0001f600":1,"\uffff":2,"z":3,"\u00e9":4,"":5,"a\\u0000":6,"a":7}'.encode(),
        "keys escaped vs raw duplicate": '{"\u00e9":1,"\\u00e9":2}'.encode(),
        "keys escape duplicate ascii": b'{"a":1,"\\u0061":2}',
        "keys nested duplicate": b'{"a":{"b":1,"b":2}}',
        "keys sorted already": b'{"a":1,"b":{"c":[1,2],"d":null}}',
        "keys reverse": b'{"d":1,"c":2,"b":3,"a":4}',
        "keys prefix": b'{"ab":1,"a":2,"abc":3}',
        "keys escapes": b'{"\\t":1,"\\n":2,"\\"":3,"\\\\":4,"\\/":5}',
        "strings escapes canonical": b'["\\u001f\\u0000\\u007f\\u00e9\\/\\b\\f\\n\\r\\t\\"\\\\", "\\u2028"]',
        "strings raw utf8 all widths": '["a\u00e9\u20ac\U0001f600"]'.encode(),
        # Known answers from the Rust canonical writers.
        "rust receipt order": '{"z":[true,null,{"b":2,"a":1}],"a":"\u00e9"}'.encode(),
        "rust receipt fractional": b'{"amount":1.25}',
        "rust receipt unsafe height": b'{"height":9007199254740992}',
        "rust audit order": b'{"b":2,"a":{"d":4,"c":3}}',
        "kasumi BODY": b'{"$serde_json::private::Number":"literal","a":{"$serde_json::private::RawValue":"null"},'
                       b'"b":[{"a":true,"z":900719925474099312345678901234567890.123456789}],"q\\"\\\\\\n":"escaped"}',
        "kasumi number marker 1e400": b'{"$serde_json::private::Number":"1e400"}',
    }
    n = {
        "n_array_1_true_without_comma": b"[1 true]", "n_array_colon_instead_of_comma": b'["": 1]',
        "n_array_comma_after_close": b'[""],', "n_array_comma_and_number": b"[,1]",
        "n_array_double_comma": b"[1,,2]", "n_array_double_extra_comma": b'["x",,]',
        "n_array_extra_close": b'["x"]]', "n_array_extra_comma": b'["",]',
        "n_array_incomplete": b'["x"', "n_array_incomplete_invalid_value": b"[x",
        "n_array_inner_array_no_comma": b"[3[4]]", "n_array_items_separated_by_semicolon": b"[1:2]",
        "n_array_just_comma": b"[,]", "n_array_just_minus": b"[-]", "n_array_missing_value": b'[   , ""]',
        "n_array_newlines_unclosed": b'["a",\n4\n,1,', "n_array_number_and_comma": b"[1,]",
        "n_array_number_and_several_commas": b"[1,,]", "n_array_star_inside": b"[*]",
        "n_array_unclosed": b'[""', "n_array_unclosed_trailing_comma": b"[1,",
        "n_array_unclosed_with_object_inside": b"[{}", "n_incomplete_false": b"[fals]",
        "n_incomplete_null": b"[nul]", "n_incomplete_true": b"[tru]",
        "n_number_++": b"[++1234]", "n_number_+1": b"[+1]", "n_number_+Inf": b"[+Inf]",
        "n_number_-01": b"[-01]", "n_number_-1.0.": b"[-1.0.]", "n_number_-2.": b"[-2.]",
        "n_number_-NaN": b"[-NaN]", "n_number_.-1": b"[.-1]", "n_number_.2e-3": b"[.2e-3]",
        "n_number_0.1.2": b"[0.1.2]", "n_number_0.3e+": b"[0.3e+]", "n_number_0.3e": b"[0.3e]",
        "n_number_0.e1": b"[0.e1]", "n_number_0_capital_E+": b"[0E+]", "n_number_0_capital_E": b"[0E]",
        "n_number_0e+": b"[0e+]", "n_number_0e": b"[0e]", "n_number_1.0e+": b"[1.0e+]",
        "n_number_1.0e-": b"[1.0e-]", "n_number_1.0e": b"[1.0e]", "n_number_1_000": b"[1 000.0]",
        "n_number_1eE2": b"[1eE2]", "n_number_2.e+3": b"[2.e+3]", "n_number_2.e-3": b"[2.e-3]",
        "n_number_2.e3": b"[2.e3]", "n_number_9.e+": b"[9.e+]", "n_number_Inf": b"[Inf]",
        "n_number_NaN": b"[NaN]", "n_number_Infinity": b"[Infinity]", "n_number_minus_Infinity": b"[-Infinity]",
        "n_number_U+FF11_fullwidth_digit_one": '[\uff11]'.encode(), "n_number_expression": b"[1+2]",
        "n_number_hex_1_digit": b"[0x1]", "n_number_hex_2_digits": b"[0x42]",
        "n_number_infinity": b"[infinity]", "n_number_invalid+-": b"[0e+-1]",
        "n_number_invalid-negative-real": b"[-123.123foo]", "n_number_minus_space_1": b"[- 1]",
        "n_number_neg_int_starting_with_zero": b"[-012]", "n_number_neg_real_without_int_part": b"[-.123]",
        "n_number_neg_with_garbage_at_end": b"[-1x]", "n_number_real_garbage_after_e": b"[1ea]",
        "n_number_real_without_fractional_part": b"[1.]", "n_number_starting_with_dot": b"[.123]",
        "n_number_with_alpha": b"[1.2a-3]", "n_number_with_alpha_char": b"[1.8011670033376514H-308]",
        "n_number_with_leading_zero": b"[012]",
        "n_object_bad_value": b'["x", truth]', "n_object_bracket_key": b"{[: \"x\"}\n",
        "n_object_comma_instead_of_colon": b'{"x", null}', "n_object_double_colon": b'{"x"::"b"}',
        "n_object_emoji": '{\U0001f1e8\U0001f1ed}'.encode(), "n_object_garbage_at_end": b'{"a":"a" 123}',
        "n_object_key_with_single_quotes": b"{key: 'value'}", "n_object_missing_colon": b'{"a" b}',
        "n_object_missing_key": b'{:"b"}', "n_object_missing_semicolon": b'{"a" "b"}',
        "n_object_missing_value": b'{"a":', "n_object_no-colon": b'{"a"',
        "n_object_non_string_key": b"{1:1}", "n_object_repeated_null_null": b"{null:null,null:null}",
        "n_object_several_trailing_commas": b'{"id":0,,,,,}', "n_object_single_quote": b"{'a':0}",
        "n_object_trailing_comma": b'{"id":0,}', "n_object_trailing_comment": b'{"a":"b"}/**/',
        "n_object_trailing_comment_slash_open": b'{"a":"b"}//', "n_object_two_commas_in_a_row": b'{"a":"b",,"c":"d"}',
        "n_object_unquoted_key": b'{a: "b"}', "n_object_unterminated-value": b'{"a":"a',
        "n_object_with_single_string": b'{ "foo" : "bar", "a" }', "n_object_with_trailing_garbage": b'{"a":"b"}#',
        "n_single_space": b" ", "n_string_1_surrogate_then_escape": b'["\\uD800\\"]',
        "n_string_1_surrogate_then_escape_u": b'["\\uD800\\u"]', "n_string_1_surrogate_then_escape_u1": b'["\\uD800\\u1"]',
        "n_string_1_surrogate_then_escape_u1x": b'["\\uD800\\u1x"]', "n_string_accentuated_char_no_quotes": '[\u00e9]'.encode(),
        "n_string_backslash_00": b'["\\\x00"]', "n_string_escape_x": b'["\\x00"]',
        "n_string_escaped_backslash_bad": b'["\\\\\\"]', "n_string_escaped_ctrl_char_tab": b'["\\\t"]',
        "n_string_escaped_emoji": '["\\\U0001f300"]'.encode(), "n_string_incomplete_escape": b'["\\"]',
        "n_string_incomplete_escaped_character": b'["\\u00A"]', "n_string_incomplete_surrogate": b'["\\uD834\\uDd"]',
        "n_string_incomplete_surrogate_escape_invalid": b'["\\uD800\\uD800\\x"]', "n_string_invalid-utf-8-in-escape": b'["\\u\xe5"]',
        "n_string_invalid_backslash_esc": b'["\\a"]', "n_string_invalid_unicode_escape": b'["\\uqqqq"]',
        "n_string_invalid_utf8_after_escape": b'["\\\xe5"]', "n_string_leading_uescaped_thinspace": b'[\\u0020"asd"]',
        "n_string_no_quotes_with_bad_escape": b"[\\n]", "n_string_single_doublequote": b'"',
        "n_string_single_quote": b"['single quote']", "n_string_single_string_no_double_quotes": b"abc",
        "n_string_start_escape_unclosed": b'["\\', "n_string_unescaped_ctrl_char": b'["a\x00a"]',
        "n_string_unescaped_newline": b'["new\nline"]', "n_string_unescaped_tab": b'["\t"]',
        "n_string_unicode_CapitalU": b'"\\UA66D"', "n_string_with_trailing_garbage": b'""x',
        "n_structure_U+2060_word_joined": '[\u2060]'.encode(), "n_structure_UTF8_BOM_no_data": b"\xef\xbb\xbf",
        "n_structure_angle_bracket_.": b"<.>", "n_structure_angle_bracket_null": b"[<null>]",
        "n_structure_array_trailing_garbage": b"[1]x", "n_structure_array_with_extra_array_close": b"[1]]",
        "n_structure_array_with_unclosed_string": b'["asd]', "n_structure_ascii-unicode-identifier": 'a\u00e5'.encode(),
        "n_structure_capitalized_True": b"[True]", "n_structure_close_unopened_array": b"1]",
        "n_structure_comma_instead_of_closing_brace": b'{"x": true,', "n_structure_double_array": b"[][]",
        "n_structure_end_array": b"]", "n_structure_incomplete_UTF8_BOM": b"\xef\xbb{}",
        "n_structure_lone-invalid-utf-8": b"\xe5", "n_structure_lone-open-bracket": b"[",
        "n_structure_no_data": b"", "n_structure_null-byte-outside-string": b"[\x00]",
        "n_structure_number_with_trailing_garbage": b"2@", "n_structure_object_followed_by_closing_object": b"{}}",
        "n_structure_object_unclosed_no_value": b'{"":', "n_structure_object_with_comment": b'{"a":/*comment*/"b"}',
        "n_structure_object_with_trailing_garbage": b'{"a": true} "x"', "n_structure_open_array_apostrophe": b"['",
        "n_structure_open_array_comma": b"[,", "n_structure_open_array_open_object": b"[{",
        "n_structure_open_array_open_string": b'["a', "n_structure_open_array_string": b'["a"',
        "n_structure_open_object": b"{", "n_structure_open_object_close_array": b"{]",
        "n_structure_open_object_comma": b"{,", "n_structure_open_object_open_array": b"{[",
        "n_structure_open_object_open_string": b'{"a', "n_structure_open_object_string_with_apostrophes": b"{'a'",
        "n_structure_single_star": b"*", "n_structure_trailing_#": b'{"a":"b"}#{}',
        "n_structure_uescaped_LF_before_string": b'[\\u000A""]', "n_structure_unclosed_array": b"[1",
        "n_structure_unclosed_array_partial_null": b"[ false, nul", "n_structure_unclosed_object": b'{"asd":"asd"',
        "n_structure_unicode-identifier": '\u00e5'.encode(), "n_structure_whitespace_U+2060_word_joiner": '[\u2060]'.encode(),
        "n_structure_whitespace_formfeed": b"[\x0c]", "n_structure_BOM_then_value": b"\xef\xbb\xbf[]",
        "n_multiple_roots": b"1 2",
        # Invalid UTF-8.
        "utf8 overlong 2-byte": b'["\xc0\x80"]', "utf8 overlong 3-byte": b'["\xe0\x80\xaf"]',
        "utf8 overlong 4-byte": b'["\xf0\x80\x80\xaf"]', "utf8 encoded surrogate": b'["\xed\xa0\x80"]',
        "utf8 above U+10FFFF": b'["\xf4\x90\x80\x80"]', "utf8 F5 lead": b'["\xf5\x80\x80\x80"]',
        "utf8 lone continuation": b'["\x80"]', "utf8 truncated 2": b'["\xc3"]', "utf8 truncated 3": b'["\xe2\x82"]',
        "utf8 truncated 4": b'["\xf0\x9f\x98"]', "utf8 FF": b'["\xff"]', "utf8 in key": b'{"\xc3\x28":1}',
        "utf8 outside string": b"[1]\xc3\xa9",
        # Lone surrogate escapes (Python accepts; serde_json and this library refuse).
        "lone high surrogate": b'["\\uD800"]', "lone low surrogate": b'["\\uDC00"]',
        "reversed surrogate pair": b'["\\uDC00\\uD800"]', "high then ascii": b'["\\uD800a"]',
        "high then high": b'["\\uD800\\uD800"]',
    }
    for k, v in y.items():
        yield k, v
    for k, v in n.items():
        yield k, v
    # Nesting boundaries: serde_json refuses a 128th nested container.
    for d in (1, 64, 65, 66, 126, 127, 128, 129, 1000, 100000):
        yield f"nested arrays {d}", b"[" * d + b"]" * d
        yield f"nested arrays {d} with scalar", b"[" * d + b"1" + b"]" * d
    for d in (64, 65, 127, 128):
        yield f"nested objects {d}", b'{"a":' * d + b"null" + b"}" * d
    yield "nested unclosed 100000", b"[" * 100000
    yield "long string", b'"' + b"x" * 70000 + b'"'
    yield "many members", b"{" + b",".join(b'"k%05d":%d' % (i, i) for i in range(500)) + b"}"
    yield "many members reversed", b"{" + b",".join(b'"k%05d":%d' % (i, i) for i in reversed(range(500))) + b"}"


ALPHABET = ["a", "b", "z", "", "\u00e9", "\u20ac", "\U0001f600", "\uffff", "\"", "\\", "\n", "\x01", "\x7f", "/", "\u2028", "A"]


def random_string(rng):
    return "".join(rng.choice(ALPHABET) for _ in range(rng.randrange(0, 5)))


def encode_string(rng, s):
    out = ['"']
    for c in s:
        r = rng.random()
        if c == '"' or c == "\\" or ord(c) < 0x20 or r < 0.2:
            if ord(c) > 0xFFFF:
                v = ord(c) - 0x10000
                hi, lo = 0xD800 + (v >> 10), 0xDC00 + (v & 0x3FF)
                fmt = "\\u%04X\\u%04x" if rng.random() < 0.5 else "\\u%04x\\u%04X"
                out.append(fmt % (hi, lo))
            elif c in SHORT and rng.random() < 0.6:
                out.append(SHORT[c])
            elif c == "/" and rng.random() < 0.5:
                out.append("\\/")
            else:
                out.append(("\\u%04X" if rng.random() < 0.5 else "\\u%04x") % ord(c))
        else:
            out.append(c)
    out.append('"')
    return "".join(out)


def random_number(rng):
    choice = rng.random()
    if choice < 0.5:
        return str(rng.choice([0, 1, -1, 7, 2**53 - 1, 2**53, -2**53, 2**63, 2**64, -2**63 - 1,
                               2**127, 2**128, rng.randrange(-10**20, 10**20)]))
    if choice < 0.6:
        return "-0"
    mant = rng.choice(["0", "1", "12", "-3", "-0"])
    frac = rng.choice(["", ".5", ".25", ".0", ".125"])
    exp = rng.choice(["", "e5", "E5", "e+5", "E-5", "e-0", "E+12"])
    if frac == "" and exp == "":
        frac = ".5"
    return mant + frac + exp


def ws(rng):
    return rng.choice(["", "", "", " ", "\n", "\t", "\r\n", "  "])


def random_value(rng, depth):
    r = rng.random()
    if depth > 4 or r < 0.35:
        k = rng.randrange(6)
        if k == 0:
            return "null"
        if k == 1:
            return rng.choice(["true", "false"])
        if k < 4:
            return random_number(rng)
        return encode_string(rng, random_string(rng))
    if r < 0.65:
        items = [random_value(rng, depth + 1) for _ in range(rng.randrange(0, 4))]
        return "[" + ws(rng) + ("," + ws(rng)).join(items) + ws(rng) + "]"
    keys = [random_string(rng) for _ in range(rng.randrange(0, 5))]
    if rng.random() < 0.3:
        keys.sort(key=lambda k: k.encode())
    members = [ws(rng) + encode_string(rng, k) + ws(rng) + ":" + ws(rng) + random_value(rng, depth + 1)
               for k in keys]
    return "{" + ",".join(members) + ws(rng) + "}"


def mutate(rng, doc):
    b = bytearray(doc)
    for _ in range(rng.randrange(1, 3)):
        op = rng.randrange(3)
        i = rng.randrange(len(b) + 1)
        if op == 0 and b:
            del b[min(i, len(b) - 1)]
        elif op == 1:
            b.insert(i, rng.choice(b'{}[]:,"\\ 0123456789-+.eEtfn\x00\x80\xc3\xff'))
        elif b:
            b[min(i, len(b) - 1)] = rng.randrange(256)
    return bytes(b)


def generated(count, seed):
    rng = random.Random(seed)
    for i in range(count):
        doc = (ws(rng) + random_value(rng, 0) + ws(rng)).encode("utf-8")
        yield f"random {i}", doc
        if i % 2 == 0:
            yield f"mutated {i}", mutate(rng, doc)


EXACT = [
    ("exact all present", b'{"a":1,"b":2}', b"a\0b\0c"),
    ("exact unknown", b'{"a":1,"x":2}', b"a\0b"),
    ("exact duplicate", b'{"a":1,"a":2}', b"a\0b"),
    ("exact escaped duplicate", b'{"a":1,"\\u0061":2}', b"a\0b"),
    ("exact required missing", b'{"b":2}', b"a\0b"),
    ("exact empty object", b"{}", b"a"),
    ("exact escaped key", b'{"\\u00e9":1}', "\u00e9".encode() + b"\0x"),
    ("exact empty name", b'{"":1}', b"\0a"),
    ("exact 64 names", b'{"n63":1}', b"\0".join(b"n%d" % i for i in range(64))),
    ("exact 65 names", b'{"n0":1}', b"\0".join(b"n%d" % i for i in range(65))),
    ("exact not an object", b"[1]", b"a"),
]


# Known answers from the Rust canonical writers' unit tests, checked against
# these literal bytes (not against the Python implementation above).
KASUMI_BODY = (b'{"$serde_json::private::Number":"literal","a":{"$serde_json::private::RawValue":"null"},'
               b'"b":[{"a":true,"z":900719925474099312345678901234567890.123456789}],"q\\"\\\\\\n":"escaped"}')
KASUMI_BODY_REVERSED = (b'{"q\\"\\\\\\n":"escaped","b":[{"z":900719925474099312345678901234567890.123456789,'
                        b'"a":true}],"a":{"$serde_json::private::RawValue":"null"},'
                        b'"$serde_json::private::Number":"literal"}')
KATS = [
    # niue-core validation_fee_browser_receipt.rs tests.
    ("receipt sorts nested keys", "r", '{"z":[true,null,{"b":2,"a":1}],"a":"\u00e9"}'.encode(),
     '{"a":"\u00e9","z":[true,null,{"a":1,"b":2}]}'.encode()),
    ("receipt refuses a fraction", "r", b'{"amount":1.25}', None),
    ("receipt refuses 2^53", "r", b'{"height":9007199254740992}', None),
    # niue-core audit tests.
    ("audit sorts nested keys", "c", b'{"b":2,"a":{"d":4,"c":3}}', b'{"a":{"c":3,"d":4},"b":2}'),
    # kasumi-types tests/canonical_json.rs: literal_json_has_one_explicit_byte_contract.
    ("kasumi BODY", "c", KASUMI_BODY, KASUMI_BODY),
    ("kasumi BODY from reversed keys", "c", KASUMI_BODY_REVERSED, KASUMI_BODY),
    ("kasumi number marker key", "c", b'{"$serde_json::private::Number":"1e400"}',
     b'{"$serde_json::private::Number":"1e400"}'),
    ("kasumi number 1e400", "c", b"1e400", b"1e+400"),
    ("kasumi long fraction 1", "c", b"1.0000000000000000000000000001", b"1.0000000000000000000000000001"),
    ("kasumi long fraction 2", "c", b"1.0000000000000000000000000002", b"1.0000000000000000000000000002"),
]


def record(op, doc, names=b""):
    return struct.pack(">cHI", op.encode(), len(names), len(doc)) + names + doc


def expectations(name, doc):
    """(op, expected line or None for "any err") for every operation."""
    try:
        v = reference_parse(doc)
    except Reject:
        return [(op, None) for op in "vdcrwk"], False
    rows = [("v", "ok"), ("d", "ok " + dump(v))]
    for op, receipt in (("c", False), ("r", True)):
        try:
            c = canonical(v, receipt)
            flags = "ICLV" + ("S" if c == doc else "s")
            rows.append((op, "ok " + c.hex() + " " + flags))
        except Reject:
            rows.append((op, None))
    rows.append(("w", "ok " + compact(v).hex()))
    refusal = writer_refusal_value(v)
    if refusal is not None:
        rows.append(("k", f"refused {refusal}"))
    else:
        rows.append(("k", "ok " + canonical(v, False).hex()))
    return rows, True


def run(command, data):
    return subprocess.run(command, cwd=HERE, input=data, stdout=subprocess.PIPE,
                          check=True).stdout.decode("utf-8", "replace").splitlines()


def run_batches(command, records, budget):
    """Runs the interpreter on batches of at most `budget` record bytes: the
    reference interpreter stops a run after 10^7 execution steps. A record
    whose own run exceeds the limit is reported as None (skipped)."""
    lines = []
    batch = []
    size = 0

    def flush(group):
        if not group:
            return
        result = subprocess.run(command, cwd=HERE, input=b"".join(group), stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE)
        out = result.stdout.decode("utf-8", "replace").splitlines()
        if result.returncode == 0 and len(out) == len(group):
            lines.extend(out)
            return
        if b"K0507" not in result.stderr:
            sys.stderr.write(result.stderr.decode("utf-8", "replace"))
            raise SystemExit(f"interpreter failed (status {result.returncode})")
        if len(group) == 1:
            lines.append(None)
            return
        half = len(group) // 2
        flush(group[:half])
        flush(group[half:])

    for r in records:
        if batch and size + len(r) > budget:
            flush(batch)
            batch, size = [], 0
        batch.append(r)
        size += len(r)
    flush(batch)
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=shutil.which("kamotsu"))
    parser.add_argument("--backend", choices=["both", "native", "interpreter"], default="both")
    parser.add_argument("--random", type=int, default=600)
    parser.add_argument("--seed", type=int, default=8259)
    parser.add_argument("--batch", type=int, default=40000,
                        help="record bytes per interpreter run")
    parser.add_argument("--skip-build", action="store_true",
                        help="use the existing target/debug/json_vectors")
    args = parser.parse_args()
    if args.kamotsu is None:
        parser.error("supply --kamotsu /path/to/kamotsu")
    kamotsu = Path(args.kamotsu).resolve(strict=True)

    corpus = list(handwritten()) + list(generated(args.random, args.seed))
    records, expected, labels = [], [], []
    accepted = rejected = 0
    differences = Counter()
    for name, doc in corpus:
        rows, ok = expectations(name, doc)
        accepted += ok
        rejected += not ok
        if not ok and python_default_accepts(doc):
            differences[deliberate_reason(doc)] += 1
        for op, line in rows:
            records.append(record(op, doc))
            expected.append(line)
            labels.append(f"{name} [{op}]")
    for name, doc, names in EXACT:
        try:
            line = exact(reference_parse(doc), names)
        except Reject:
            line = None
        records.append(record("x", doc, names))
        expected.append(None if line in (None, "err") else line)
        labels.append(f"{name} [x]")
    for name, op, doc, want in KATS:
        records.append(record(op, doc))
        expected.append(None if want is None else "ok " + want.hex())
        labels.append(f"known answer: {name} [{op}]")
    data = b"".join(records)

    def check(backend, output):
        skipped = sum(line is None for line in output)
        if len(output) != len(expected):
            raise AssertionError(f"{backend}: {len(output)} lines for {len(expected)} records")
        errors = []
        for label, want, got in zip(labels, expected, output, strict=True):
            if got is None:
                continue
            if want is None:
                if not got.startswith("err"):
                    errors.append(f"{label}: expected a refusal, got {got[:200]!r}")
            elif want.startswith("err ") or label.startswith("known answer"):
                if got != want and not got.startswith(want + " "):
                    errors.append(f"{label}: expected {want!r}, got {got[:200]!r}")
            elif got != want:
                errors.append(f"{label}: expected {want[:200]!r}, got {got[:200]!r}")
        for label, got in zip(labels, output, strict=True):
            if got is None:
                print(f"{backend}: skipped (step limit): {label}")
        if errors:
            print(f"{backend}: {len(errors)} mismatches", file=sys.stderr)
            for e in errors[:60]:
                print("  " + e, file=sys.stderr)
            raise SystemExit(1)
        note = f", {skipped} skipped at the interpreter step limit" if skipped else ""
        print(f"{backend}: {len(expected) - skipped} records agree{note} ({len(corpus)} documents: "
              f"{accepted} accepted, {rejected} refused; {len(EXACT)} exact-object cases; "
              f"{len(KATS)} Rust known answers)", flush=True)

    if args.backend in ("both", "native"):
        if not args.skip_build:
            subprocess.run([kamotsu, "--package", HERE, "build"], check=True)
        check("native", run([HERE / "target/debug/json_vectors"], data))
    if args.backend in ("both", "interpreter"):
        check("interpreter", run_batches([kamotsu, "--package", HERE, "run"], records,
                                         args.batch))
    print("Python json default accepts but the library refuses (deliberate):")
    for reason, n in sorted(differences.items()):
        print(f"  {n:5d}  {reason}")
    if differences.get("UNEXPLAINED"):
        raise SystemExit("unexplained acceptance difference")


if __name__ == "__main__":
    main()
