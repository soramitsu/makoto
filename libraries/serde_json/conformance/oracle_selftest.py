"""Validates serde_oracle.py against every error-position expectation in
serde_json 1.0.151's own tests (tests/test.rs and tests/debug.rs, read from
/Users/takemiyamakoto/soramitsudev/kasumi/vendor/serde_json-1.0.151/tests;
the line numbers below are test.rs lines). Each case is copied by hand with
the Rust type it is decoded into, expressed in the oracle's type notation.

Also checks the property test.rs:632-639 asserts in `test_parse_ok`: every
proper prefix of a non-number document is an EOF error for Value and for
IgnoredAny (the inputs are the test_parse_ok documents of the tests above).

Run: /opt/homebrew/bin/python3.12 -I conformance/oracle_selftest.py
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import serde_oracle as so  # noqa: E402

UNIT = ('unit',)
BOOL = ('bool',)
CHAR = ('char',)
F64 = ('f64',)
STRING = ('string',)
VALUE = ('value',)
IGNORED = ('ignored',)
RAW = ('raw',)
INNER = ('struct', 'Inner', [('a', UNIT, False), ('b', ('int', 'usize'), False),
                             ('c', ('vec', STRING), False)], False)
OUTER = ('struct', 'Outer', [('inner', ('vec', INNER), False)], False)
ANIMAL = ('enum', 'Animal', [
    ('Dog', 'unit'),
    ('Frog', 'tuple', [STRING, ('vec', ('int', 'isize'))]),
    ('Cat', 'struct', [('age', ('int', 'usize'), False), ('name', STRING, False)]),
    ('AntHive', 'newtype', ('vec', STRING)),
], True)  # #[serde(deny_unknown_fields)] on Animal (test.rs:66)
FOO = ('struct', 'Foo', [('x', ('int', 'u32'), False)], False)

L1E309 = '1' + '0' * 309

CASES = [
    # test.rs:697 test_parse_null::<()>
    (UNIT, b'n', 'EOF while parsing a value at line 1 column 1'),
    (UNIT, b'nul', 'EOF while parsing a value at line 1 column 3'),
    (UNIT, b'nulla', 'trailing characters at line 1 column 5'),
    # 708 bool
    (BOOL, b't', 'EOF while parsing a value at line 1 column 1'),
    (BOOL, b'truz', 'expected ident at line 1 column 4'),
    (BOOL, b'f', 'EOF while parsing a value at line 1 column 1'),
    (BOOL, b'faz', 'expected ident at line 1 column 3'),
    (BOOL, b'truea', 'trailing characters at line 1 column 5'),
    (BOOL, b'falsea', 'trailing characters at line 1 column 6'),
    # 727 char
    (CHAR, b'"ab"', 'invalid value: string "ab", expected a character at line 1 column 4'),
    (CHAR, b'10', 'invalid type: integer `10`, expected a character at line 1 column 2'),
    # 756 f64 (the long literals at 780-803 measured from the file: 310, 305, 303 bytes)
    (F64, b'+', 'expected value at line 1 column 1'),
    (F64, b'.', 'expected value at line 1 column 1'),
    (F64, b'-', 'EOF while parsing a value at line 1 column 1'),
    (F64, b'00', 'invalid number at line 1 column 2'),
    (F64, b'0x80', 'trailing characters at line 1 column 2'),
    (F64, b'\\0', 'expected value at line 1 column 1'),
    (F64, b'.0', 'expected value at line 1 column 1'),
    (F64, b'0.', 'EOF while parsing a value at line 1 column 2'),
    (F64, b'1.', 'EOF while parsing a value at line 1 column 2'),
    (F64, b'1.a', 'invalid number at line 1 column 3'),
    (F64, b'1.e1', 'invalid number at line 1 column 3'),
    (F64, b'1e', 'EOF while parsing a value at line 1 column 2'),
    (F64, b'1e+', 'EOF while parsing a value at line 1 column 3'),
    (F64, b'1a', 'trailing characters at line 1 column 2'),
    (F64, b'100e777777777777777777777777777', 'number out of range at line 1 column 14'),
    (F64, b'-100e777777777777777777777777777', 'number out of range at line 1 column 15'),
    (F64, L1E309.encode(), 'number out of range at line 1 column 310'),
    (F64, ('1' + '0' * 300 + '.0e9').encode(), 'number out of range at line 1 column 305'),
    (F64, ('1' + '0' * 300 + 'e9').encode(), 'number out of range at line 1 column 303'),
    # 1068 String
    (STRING, b'"', 'EOF while parsing a string at line 1 column 1'),
    (STRING, b'"lol', 'EOF while parsing a string at line 1 column 4'),
    (STRING, b'"lol"a', 'trailing characters at line 1 column 6'),
    (STRING, b'"\\uD83C\\uFFFF"', 'lone leading surrogate in hex escape at line 1 column 13'),
    (STRING, b'"\n"', 'control character (\\u0000-\\u001F) found while parsing a string at line 2 column 0'),
    (STRING, b'"\x1f"', 'control character (\\u0000-\\u001F) found while parsing a string at line 1 column 2'),
    # 1086 String, slices
    (STRING, bytes([34, 159, 146, 150, 34]), 'invalid unicode code point at line 1 column 5'),
    (STRING, bytes([34, 92, 110, 159, 146, 150, 34]), 'invalid unicode code point at line 1 column 7'),
    (STRING, bytes([34, 92, 117, 48, 48, 51]), 'EOF while parsing a string at line 1 column 6'),
    (STRING, bytes([34, 92, 117, 250, 48, 51, 48, 34]), 'invalid escape at line 1 column 7'),
    (STRING, bytes([34, 92, 117, 48, 250, 51, 48, 34]), 'invalid escape at line 1 column 7'),
    (STRING, bytes([34, 92, 117, 48, 48, 250, 48, 34]), 'invalid escape at line 1 column 7'),
    (STRING, bytes([34, 92, 117, 48, 48, 51, 250, 34]), 'invalid escape at line 1 column 7'),
    (STRING, bytes([34, 10, 34]), 'control character (\\u0000-\\u001F) found while parsing a string at line 2 column 0'),
    (STRING, bytes([34, 31, 34]), 'control character (\\u0000-\\u001F) found while parsing a string at line 1 column 2'),
    # 1142 Vec<f64>
    (('vec', F64), b'[', 'EOF while parsing a list at line 1 column 1'),
    (('vec', F64), b'[ ', 'EOF while parsing a list at line 1 column 2'),
    (('vec', F64), b'[1', 'EOF while parsing a list at line 1 column 2'),
    (('vec', F64), b'[1,', 'EOF while parsing a value at line 1 column 3'),
    (('vec', F64), b'[1,]', 'trailing comma at line 1 column 4'),
    (('vec', F64), b'[1 2]', 'expected `,` or `]` at line 1 column 4'),
    (('vec', F64), b'[]a', 'trailing characters at line 1 column 3'),
    # 1176 BTreeMap<String, u32>
    (('map', STRING, ('int', 'u32')), b'{', 'EOF while parsing an object at line 1 column 1'),
    (('map', STRING, ('int', 'u32')), b'{ ', 'EOF while parsing an object at line 1 column 2'),
    (('map', STRING, ('int', 'u32')), b'{1', 'key must be a string at line 1 column 2'),
    (('map', STRING, ('int', 'u32')), b'{ "a"', 'EOF while parsing an object at line 1 column 5'),
    (('map', STRING, ('int', 'u32')), b'{"a"', 'EOF while parsing an object at line 1 column 4'),
    (('map', STRING, ('int', 'u32')), b'{"a" ', 'EOF while parsing an object at line 1 column 5'),
    (('map', STRING, ('int', 'u32')), b'{"a" 1', 'expected `:` at line 1 column 6'),
    (('map', STRING, ('int', 'u32')), b'{"a":', 'EOF while parsing a value at line 1 column 5'),
    (('map', STRING, ('int', 'u32')), b'{"a":1', 'EOF while parsing an object at line 1 column 6'),
    (('map', STRING, ('int', 'u32')), b'{"a":1 1', 'expected `,` or `}` at line 1 column 8'),
    (('map', STRING, ('int', 'u32')), b'{"a":1,', 'EOF while parsing a value at line 1 column 7'),
    (('map', STRING, ('int', 'u32')), b'{}a', 'trailing characters at line 1 column 3'),
    # 1221 Outer
    (OUTER, b'5', 'invalid type: integer `5`, expected struct Outer at line 1 column 1'),
    (OUTER, b'"hello"', 'invalid type: string "hello", expected struct Outer at line 1 column 7'),
    (OUTER, b'{"inner": true}', 'invalid type: boolean `true`, expected a sequence at line 1 column 14'),
    (OUTER, b'{}', 'missing field `inner` at line 1 column 2'),
    (OUTER, b'{"inner": [{"b": 42, "c": []}]}', 'missing field `a` at line 1 column 29'),
    # 1312 Animal
    (ANIMAL, b'{}', 'expected value at line 1 column 2'),
    (ANIMAL, b'[]', 'expected value at line 1 column 1'),
    (ANIMAL, b'"unknown"', 'unknown variant `unknown`, expected one of `Dog`, `Frog`, `Cat`, `AntHive` at line 1 column 9'),
    (ANIMAL, b'{"unknown":null}', 'unknown variant `unknown`, expected one of `Dog`, `Frog`, `Cat`, `AntHive` at line 1 column 10'),
    (ANIMAL, b'{"Dog":', 'EOF while parsing a value at line 1 column 7'),
    (ANIMAL, b'{"Dog":}', 'expected value at line 1 column 8'),
    (ANIMAL, b'{"Dog":{}}', 'invalid type: map, expected unit at line 1 column 7'),
    (ANIMAL, b'"Frog"', 'invalid type: unit variant, expected tuple variant'),
    (ANIMAL, b'"Frog" 0 ', 'invalid type: unit variant, expected tuple variant'),
    (ANIMAL, b'{"Frog":{}}', 'invalid type: map, expected tuple variant Animal::Frog at line 1 column 8'),
    (ANIMAL, b'{"Cat":[]}', 'invalid length 0, expected struct variant Animal::Cat with 2 elements at line 1 column 9'),
    (ANIMAL, b'{"Cat":[0]}', 'invalid length 1, expected struct variant Animal::Cat with 2 elements at line 1 column 10'),
    (ANIMAL, b'{"Cat":[0, "", 2]}', 'trailing characters at line 1 column 16'),
    (ANIMAL, b'{"Cat":{"age": 5, "name": "Kate", "foo":"bar"}', 'unknown field `foo`, expected `age` or `name` at line 1 column 39'),
    (ANIMAL, b'{"Cat":[0, "Kate",]}', 'trailing comma at line 1 column 19'),
    (ANIMAL, b'{"Cat":{"age": 2, "name": "Kate",}}', 'trailing comma at line 1 column 34'),
    # 1405 BTreeMap<String, String>
    (('map', STRING, STRING), b'{\n  "foo":\n "bar"', 'EOF while parsing an object at line 3 column 6'),
    # 1438 Foo { x: u32 }
    (FOO, b'{}', 'missing field `x` at line 1 column 2'),
    # 1913 Value, 129 brackets
    (VALUE, b'[' * 129, 'recursion limit exceeded at line 1 column 128'),
    # 1940 BTreeMap<i32, ()>
    (('map', ('int', 'i32'), UNIT), b'{"x":null}', 'invalid value: expected key to be a number in quotes at line 1 column 2'),
    (('map', ('int', 'i32'), UNIT), b'{" 123":null}', 'invalid value: expected key to be a number in quotes at line 1 column 2'),
    (('map', ('int', 'i32'), UNIT), b'{"123 ":null}', 'expected `"` at line 1 column 6'),
    # 2004 BTreeMap<Float, ()> (Float deserializes through f32: a numeric key)
    (('map', F64, UNIT), b'{"x": null}', 'invalid value: expected key to be a number in quotes at line 1 column 2'),
    # 2299 i128, 2310 u128
    (('i128',), b'-170141183460469231731687303715884105729', 'number out of range at line 1 column 40'),
    (('i128',), b'170141183460469231731687303715884105728', 'number out of range at line 1 column 39'),
    (('u128',), b'-1', 'number out of range at line 1 column 1'),
    (('u128',), b'340282366920938463463374607431768211456', 'number out of range at line 1 column 39'),
    # 2613 String
    (STRING, b'"\t\n\r"', 'control character (\\u0000-\\u001F) found while parsing a string at line 1 column 2'),
    # 2510 test_raw_invalid_utf8 (Value and Box<RawValue>)
    (VALUE, bytes([34, 0xCE, 0xF8, 34]), 'invalid unicode code point at line 1 column 4'),
    (RAW, bytes([34, 0xCE, 0xF8, 34]), 'invalid unicode code point at line 1 column 4'),
    # debug.rs:52 (Debug shows line 1 column 2)
    (VALUE, b'{0}', 'key must be a string at line 1 column 2'),
]

# test.rs:2595 test_control_character_search
for n in range(16):
    for m in range(16):
        CASES.append((STRING, ('"%s\n%s"' % (' ' * n, ' ' * m)).encode(),
                      'control character (\\u0000-\\u001F) found while parsing a string at line 2 column 0'))

# test.rs:1891 test_stack_overflow: 127 nested arrays parse.
OK_CASES = [(VALUE, (b'[' * 127) + (b']' * 127))]

# Documents from the test_parse_ok calls of the tests above (prefix property).
PARSE_OK_DOCS = [
    b'null', b'true', b'false', b'"foo"', b'"\\""', b'"\\b"', b'"\\n"', b'"\\u12ab"',
    b'"\\uAB12"', b'"\\uD83C\\uDF95"', b'[]', b'[ ]', b'[null]', b' [ null ] ',
    b'[true]', b'[3,1]', b' [ 3 , 1 ] ', b'[[3], [1, 2]]', b'{}', b'{ }',
    b'{"a":3}', b'{ "a" : 3 }', b'{"a":3,"b":4}', b' { "a" : 3 , "b" : 4 } ',
    b'{"a": {"b": 3, "c": 4}}', b'{"c":null}', b'"Dog"', b' "Dog" ',
    b'{"Frog":["Henry",[]]}', b' { "Frog": [ "Henry" , [ 349, 102 ] ] } ',
    b'{"Cat": {"age": 5, "name": "Kate"}}',
    b' { "Cat" : { "age" : 5 , "name" : "Kate" } } ',
    b' { "AntHive" : ["Bob", "Stuart"] } ', b'{"x":null}', b'[[[]]]',
]

EOF_CODES = {'EofWhileParsingList', 'EofWhileParsingObject',
             'EofWhileParsingString', 'EofWhileParsingValue'}


def main():
    bad = 0
    for ty, data, want in CASES:
        r = so.result(data, ty)
        got = r[1].display() if r[0] == 'err' else 'ok'
        if got != want:
            bad += 1
            print('MISMATCH', ty[0], data[:60], '\n   want', want, '\n   got ', got)
    for ty, data in OK_CASES:
        r = so.result(data, ty)
        if r[0] != 'ok':
            bad += 1
            print('MISMATCH expected ok', data[:40], r[1].display())
    prefixes = 0
    for doc in PARSE_OK_DOCS:
        if so.result(doc, VALUE)[0] != 'ok':
            bad += 1
            print('MISMATCH test_parse_ok document refused', doc)
        trimmed = doc.rstrip()
        for i in range(len(trimmed)):
            for ty in (VALUE, IGNORED):
                r = so.result(doc[:i], ty)
                prefixes += 1
                if r[0] != 'err' or r[1].code not in EOF_CODES:
                    bad += 1
                    print('MISMATCH prefix not EOF', ty[0], doc[:i], r)
    print('oracle self-test: %d expectations from serde_json tests, %d prefix checks, '
          '%d mismatches' % (len(CASES) + len(OK_CASES) + len(PARSE_OK_DOCS), prefixes, bad))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
