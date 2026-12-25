"""Typed conformance of rule S2 (serde_json lane): positions and texts.

Builds the `serde_typed` driver (conformance/serde/src/main.mkt), which
decodes each body as one fixed Rust type with only `json_serde` and
`json_message`, the way a service decoder following rule S2 in NOTES.md
does, and compares every output line with:

1. Rust known answers: the cases of conformance/oracle_selftest.py (copied by
   hand from serde_json 1.0.151's tests/test.rs and tests/debug.rs) whose Rust
   type is one of the driver's types exactly, plus `KNOWN` below (test.rs
   cases whose type is the driver's after renaming a struct, field or variant
   to one of the same length, so the position does not move; each names its
   test.rs line and the renaming).
2. The oracle, conformance/serde_oracle.py (a Python transcription of
   serde_json 1.0.151's de.rs/read.rs/error.rs and serde_core/serde_derive
   1.0.229, written from the Rust source), over a generated corpus: the
   `-0` matrix for every integer width, u128, i128 and f64; field-value
   substitutions in every struct, enum, sequence and map position in both
   forms (map and sequence) and with LF, CR and CRLF line breaks; missing,
   unknown and duplicate fields; invalid lengths; float texts inside
   messages; every prefix, deletion, substitution and insertion of the valid
   documents; and random documents with random mutations.

Every record runs in both wordings (`arbitrary_precision` on and off), except
`serde_json::Value`, which the library models with it on only (NOTES.md).
Non-ASCII strings inside "invalid type: string ..." are printed with Rust's
`Debug`, modelled by conformance/debug/rust_debug_model.py over the Rust
Unicode tables (the oracle covers ASCII only).

Run: /opt/homebrew/bin/python3.12 -I conformance/serde/compare_serde.py --kamotsu $K
"""
import argparse
import os
import random
import struct
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONFORMANCE = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(CONFORMANCE))
sys.path.insert(0, str(CONFORMANCE / "debug"))
import serde_oracle as so  # noqa: E402
import oracle_selftest as st  # noqa: E402
import rust_debug_model as rdm  # noqa: E402

# --- the driver's types, in the oracle's notation --------------------------------------

def INT(n):
    return ('int', n)


STRING = ('string',)
REQ = ('struct', 'Req', [('amount', INT('u64'), False), ('memo', STRING, False),
                         ('tag', ('option', ('bool',)), False)], False)
STRICT = ('struct', 'Strict', [('id', INT('u32'), False), ('name', STRING, False)], True)
OP = ('enum', 'Op', [
    ('Stop', 'unit', None),
    ('Move', 'newtype', INT('i64')),
    ('Pair', 'tuple', [INT('u8'), INT('u8')]),
    ('Rect', 'struct', [('w', INT('u32'), False), ('h', INT('u32'), False)]),
], False)
OUTER = ('struct', 'Outer', [('items', ('vec', STRICT), False), ('kind', OP, False),
                             ('note', ('option', STRING), False)], False)

TYPES = {
    1: INT('u8'), 2: INT('u16'), 3: INT('u32'), 4: INT('u64'),
    5: INT('i8'), 6: INT('i16'), 7: INT('i32'), 8: INT('i64'),
    9: ('f64',), 10: ('bool',), 11: STRING, 12: ('unit',), 13: ('u128',), 14: ('i128',),
    15: ('value',), 16: ('ignored',), 17: ('raw',),
    20: ('option', INT('u64')), 21: ('vec', INT('i32')), 22: ('map', STRING, INT('u8')),
    23: REQ, 24: STRICT, 25: OP, 26: OUTER,
}
CODE = {repr(v): k for k, v in TYPES.items()}
NAMES = {1: 'u8', 2: 'u16', 3: 'u32', 4: 'u64', 5: 'i8', 6: 'i16', 7: 'i32', 8: 'i64', 9: 'f64',
         10: 'bool', 11: 'String', 12: '()', 13: 'u128', 14: 'i128', 15: 'Value', 16: 'IgnoredAny',
         17: 'RawValue', 20: 'Option<u64>', 21: 'Vec<i32>', 22: 'BTreeMap<String,u8>', 23: 'Req',
         24: 'Strict', 25: 'Op', 26: 'Outer'}
SCALAR_INT = range(1, 9)

# test.rs cases for the driver's types after a same-length renaming.
KNOWN = [
    # test.rs:1224-1234 test_parse_struct::<Outer> (Outer is the driver's name;
    # field `inner` renamed `items`, both five bytes)
    (26, b'5', 'invalid type: integer `5`, expected struct Outer at line 1 column 1', '1224'),
    (26, b'"hello"', 'invalid type: string "hello", expected struct Outer at line 1 column 7', '1228'),
    (26, b'{"items": true}', 'invalid type: boolean `true`, expected a sequence at line 1 column 14',
     '1232 inner->items'),
    (26, b'{}', 'missing field `items` at line 1 column 2', '1234 inner->items'),
    # test.rs:1314-1326 test_parse_enum_errors::<Animal> (Animal renamed Op with its
    # variant list; Frog renamed Pair, both four bytes, both tuple variants)
    (25, b'{}', 'expected value at line 1 column 2', '1314'),
    (25, b'[]', 'expected value at line 1 column 1', '1315'),
    (25, b'"unknown"',
     'unknown variant `unknown`, expected one of `Stop`, `Move`, `Pair`, `Rect` at line 1 column 9',
     '1316 variant list'),
    (25, b'{"unknown":null}',
     'unknown variant `unknown`, expected one of `Stop`, `Move`, `Pair`, `Rect` at line 1 column 10',
     '1318 variant list'),
    (25, b'"Pair"', 'invalid type: unit variant, expected tuple variant', '1323 Frog->Pair'),
    (25, b'"Pair" 0 ', 'invalid type: unit variant, expected tuple variant', '1324 Frog->Pair'),
    (25, b'{"Pair":{}}', 'invalid type: map, expected tuple variant Op::Pair at line 1 column 8',
     '1325 Animal::Frog->Op::Pair'),
    # test.rs:1403-1407 test_multiline_errors::<BTreeMap<String, String>>: the
    # driver's Req has a String field; key `foo` renamed `memo` on line 2 only
    (23, b'{\n  "memo":\n "bar"', 'EOF while parsing an object at line 3 column 6', '1405 foo->memo'),
    # test.rs:2273-2278 null_invalid_type::<String>
    (11, b'null', 'invalid type: null, expected a string at line 1 column 4', '2278'),
]

# test.rs:831-850 test_parse_negative_zero::<f64>: each parses to a negative zero.
NEGATIVE_ZERO = [b'-0', b'-0.0', b'-0e2', b'-0.0e2', b'-1e-400',
                 b'-1e-4000000000000000000000000000000000000000000000000']

# --- expectations ------------------------------------------------------------------------

MODEL = rdm.Model()
_ascii_debug = so.rust_debug_str


def debug_str(s):
    a = _ascii_debug(s)
    return a if a is not None else rdm.str_debug_simple(MODEL, s)


so.rust_debug_str = debug_str


def f64_hex(x):
    return struct.pack('>d', x).hex()


def escape(text):
    """The driver's escaping of a message (one record, one line)."""
    return text.replace('\\', '\\\\').replace('\n', '\\n').replace('\r', '\\r')


def expected(code, body, arbitrary):
    """The line the driver must print, from the oracle."""
    ty = TYPES[code]
    try:
        v = so.from_slice(body, ty, arbitrary)
    except so.SerdeError as e:
        return 'err ' + escape(e.display())
    if code in SCALAR_INT:
        return 'ok %d' % v.value
    if code in (13, 14):
        return 'ok %d' % v
    if code == 9:
        x = v.value if v.kind == 'F64' else float(v.value)
        return 'ok f' + f64_hex(x)
    if code == 10:
        return 'ok true' if v else 'ok false'
    if code == 12:
        return 'ok null'
    if code == 11:
        return 'ok s' + v.encode('utf-8', 'surrogatepass').hex()
    if code == 17:
        return 'ok r' + v.encode('utf-8', 'surrogatepass').hex()
    return 'ok'


# --- the corpus --------------------------------------------------------------------------

NUMBERS = [
    '0', '-0', '-0.0', '-0e0', '-00', '-', '00', '1', '-1', '01', '-01', '1.', '-1.', '.5', '1.e3',
    '127', '128', '-128', '-129', '255', '256', '32767', '32768', '-32768', '-32769', '65535',
    '65536', '2147483647', '2147483648', '-2147483648', '-2147483649', '4294967295', '4294967296',
    '9223372036854775807', '9223372036854775808', '-9223372036854775808', '-9223372036854775809',
    '18446744073709551615', '18446744073709551616', '18446744073709551617', '99999999999999999999',
    '-99999999999999999999', '170141183460469231731687303715884105727',
    '170141183460469231731687303715884105728', '-170141183460469231731687303715884105728',
    '-170141183460469231731687303715884105729', '340282366920938463463374607431768211455',
    '340282366920938463463374607431768211456', '1' + '0' * 60, '-' + '1' * 45,
    '1.5', '-1.5', '0.5', '-0.5', '1e3', '1E3', '1e+3', '1e-3', '-1e3', '2.5e-3', '0.1', '0.30000000000000004',
    '1e16', '1e15', '1e-6', '1e-7', '0.000001', '0.0000001', '123456789.125', '1.0', '100.0', '3.0e2',
    '1e400', '-1e400', '1e-400', '-1e-400', '1e', '1e+', '1e-', '1ea', '1.a', '1.e', '-a', '--1',
    '1.7976931348623157e308', '1.7976931348623159e308', '4.9e-324', '5e-324', '2e-324',
    '2.2250738585072014e-308', '9007199254740993', '-9007199254740993', '12345678901234567890.5',
    '0e0', '0e400', '0.0e-400', '1' + '0' * 310 + '.5', '0.' + '0' * 330 + '1',
    '100e777777777777777777777777777', '-0e777777777777777777777777777', '1e2147483648',
    '1e-2147483649', '0.' + '0' * 20 + '1e2147483647',
]
WORDS = ['true', 'false', 'null', 'nul', 'tru', 'fals', 'nulla', 'n', 't', 'f', 'x', '+1', '.', '"x"',
         '""', '"\\u00e9"', '"\u00e9"', '"a\\nb"', '"\\ud83d\\ude00"', '"\\ud800"', '"\\uDC00x"', '"\x01"',
         '"\\q"', '"', '"abc', '[1]', '[]', '[', '{}', '{', '{"a":1}', ']', '}', ',', ':', '"Stop"',
         '"Move"', '"Pair"', '"Rect"', '"Nope"', '{"Move":1}', '[1,2]', '[1,"a"]', '[7,"x"]']
TOKENS = NUMBERS + WORDS
WRAPS = [('', ''), (' ', ' '), ('\n', ''), ('\r\n', '\t'), ('\r', ''), ('', ' x'), ('', ','),
         ('', ' 1'), ('\n\n  ', '\n ]')]

VALID = {
    20: ['null', '5', ' null ', '18446744073709551615'],
    21: ['[]', '[1,-2, 3]', '[ 2147483647 , -2147483648 ]', '[\n1,\r\n2,\r3\n]'],
    22: ['{}', '{"a":1,"b":255}', '{"a":1,"a":2}', '{\n "k\\u00e9" : 0 ,\r\n "" :7}'],
    23: ['{"amount":1,"memo":"m"}', '{"amount":18446744073709551615,"memo":"m\\n\\u00e9","tag":true}',
          '[1,"m",null]', '{"memo":"x","extra":[1,{"z":null}],"amount":0,"tag":false}',
          '{\n  "amount": 7,\r\n  "memo": "two\\r\\nlines",\r  "tag": null\n}', '[0,"",false]'],
    24: ['{"id":1,"name":"n"}', '[7,"x"]', '{"name":"a","id":4294967295}', '{\r\n"id":0,\n"name":"\\""}'],
    25: ['"Stop"', '{"Stop":null}', '{"Move":-5}', '{"Pair":[1,2]}', '{"Rect":{"w":1,"h":2}}',
          '{"Rect":[3,4]}', '{ "Move" : 9223372036854775807 }', '{\n"Pair":\r\n[ 255 ,0 ]\n}'],
    26: ['{"items":[{"id":1,"name":"a"},[2,"b"]],"kind":{"Pair":[1,2]},"note":"n"}',
          '[[],"Stop",null]', '{"kind":"Stop","items":[]}',
          '{\r\n "items": [\n  {"id": 3, "name": "c"}\r\n ],\n "kind": {"Rect": {"w": 1, "h": 2}}\n}',
          '[[[5,"e"]],{"Move":-1},"z"]', '{"items":[],"kind":{"Stop":null},"note":null}'],
    15: ['{"a":[1,2.5,-0,1e400,"x",null,true]}', '[{"":{}},[[]],-1.5e-3]', '"s"', '-0', '  0  '],
    16: ['{"a":[1,2.5,-0,1e400,"x",null,true]}', '[{"":{}},[[]],-1.5e-3]', '1e999999'],
    17: ['{"a":[1,2.5,-0,1e400,"x",null,true]}', '[{"":{}},[[]],-1.5e-3]', ' "s" '],
}

# Field-value substitution templates: `V` is replaced by each token.
TEMPLATES = {
    23: ['{"amount":V,"memo":"m"}', '{"amount":1,"memo":V}', '{"amount":1,"memo":"m","tag":V}',
         '[V,"m",true]', '[1,V]', '[1,"m",V]', '\n{\r\n "amount" :\n V ,\r "memo":"m"}',
         '{"memo":"m","other":V,"amount":1}', '{"amount":1,"amount":V}', '{"memo":V,"memo":"m"}',
         '{V:1}', '{"amount"V}', '[1,"m",true,V]', '{"amount":1,"memo":"m"V}'],
    24: ['{"id":V,"name":"n"}', '[1,V]', '{"id":1,"name":"n","x":V}', '{"id":1,"name":V}',
         '\r\n{"id":\r\nV}'],
    25: ['{"Move":V}', '{"Pair":[1,V]}', '{"Pair":[V]}', '{"Rect":{"w":V,"h":1}}', '{"Stop":V}',
         '{"Pair":V}', '{"Rect":V}', '{"Rect":[V,1]}', '{"Move":1V}', '{V:1}', '{"Rect":{"h":1,"q":V}}'],
    26: ['{"items":[{"id":1,"name":V}],"kind":"Stop"}', '{"items":V,"kind":"Stop"}',
         '{"items":[],"kind":V}', '{"items":[],"kind":"Stop","note":V}', '[[[V,"a"]],"Stop",null]',
         '[[],V,null]', '[[],"Stop",V]', '{\n"items":[\r\n{"id":1,\r"name":"a"},\nV],"kind":"Stop"}',
         '{"items":[],"kind":{"Pair":[1,V]}}', '{"kind":{"Rect":{"w":1,"h":V}},"items":[]}'],
    21: ['[1,V]', '[V]', '[\nV\r\n]'],
    22: ['{"k":V}', '{"k":1,"j":V}', '{\r\n"k":\rV}'],
    20: ['V', ' V'],
}

ZERO_MATRIX = ['-0', '-0.0', '-0e0', '0', '-00', '-']
SUBST = b'"\\,:[]{}-0.e9 \n\r\tnx\x00\x1f\xff\xc3'


class Corpus:
    def __init__(self):
        self.records = []
        self.groups = Counter()
        self.seen = set()

    def add(self, group, code, body, both=True):
        if isinstance(body, str):
            body = body.encode('utf-8')
        for arbitrary in ((True, False) if both and code != 15 else (True,)):
            key = (code, arbitrary, body)
            if key in self.seen:
                continue
            self.seen.add(key)
            self.records.append((group, code, arbitrary, body))
            self.groups[group] += 1


def mutations(doc):
    out = []
    for i in range(len(doc)):
        out.append(doc[:i])
        out.append(doc[:i] + doc[i + 1:])
        for b in SUBST:
            if doc[i] != b:
                out.append(doc[:i] + bytes([b]) + doc[i + 1:])
    for i in range(len(doc) + 1):
        for b in SUBST:
            out.append(doc[:i] + bytes([b]) + doc[i:])
    return out


def random_value(rng, ty, depth):
    """A JSON text for type `ty`, mostly well typed, sometimes not."""
    if rng.random() < 0.06:
        return rng.choice(TOKENS)
    k = ty[0]
    if k == 'int':
        lo, hi = so.INT_RANGE[ty[1]]
        return str(rng.choice([lo, hi, 0, 1, rng.randint(lo, hi), hi + 1, lo - 1]))
    if k == 'f64':
        return rng.choice(NUMBERS)
    if k == 'bool':
        return rng.choice(['true', 'false'])
    if k == 'string':
        return rng.choice(['"m"', '""', '"\\u00e9\\n"', '"a b"', '"\u00e9"', '"\\""'])
    if k == 'option':
        return 'null' if rng.random() < 0.3 else random_value(rng, ty[1], depth)
    if k == 'vec':
        return '[' + ws(rng) + (',' + ws(rng)).join(random_value(rng, ty[1], depth + 1)
                                                    for _ in range(rng.randint(0, 3))) + ']'
    if k == 'struct':
        fields = ty[2]
        if rng.random() < 0.3:
            vals = [random_value(rng, f[1], depth + 1) for f in fields[:rng.randint(0, len(fields) + 1)]]
            return '[' + ','.join(vals) + ']'
        names = [f for f in fields if rng.random() < 0.9]
        rng.shuffle(names)
        parts = ['"%s"%s:%s%s' % (f[0], ws(rng), ws(rng), random_value(rng, f[1], depth + 1)) for f in names]
        if rng.random() < 0.15:
            parts.insert(rng.randint(0, len(parts)), '"zz":[1,{"q":null}]')
        if rng.random() < 0.08 and names:
            f = rng.choice(names)
            parts.append('"%s":%s' % (f[0], random_value(rng, f[1], depth + 1)))
        return '{' + ws(rng) + (',' + ws(rng)).join(parts) + ws(rng) + '}'
    if k == 'enum':
        name, kind, payload = rng.choice(ty[2])
        if rng.random() < 0.2:
            return '"%s"' % name
        if kind == 'unit':
            body = 'null'
        elif kind == 'newtype':
            body = random_value(rng, payload, depth + 1)
        elif kind == 'tuple':
            body = '[' + ','.join(random_value(rng, t, depth + 1) for t in payload[:rng.randint(0, 3)]) + ']'
        else:
            body = random_value(rng, ('struct', '', payload, False), depth + 1)
        return '{' + ws(rng) + '"%s"%s:%s%s' % (name, ws(rng), ws(rng), body) + ws(rng) + '}'
    if k == 'map':
        return '{' + ','.join('"k%d":%s' % (i, random_value(rng, ty[2], depth + 1))
                              for i in range(rng.randint(0, 3))) + '}'
    return rng.choice(TOKENS)


def ws(rng):
    return rng.choice(['', '', '', ' ', '\n', '\r\n', '\r', '\t', ' \n '])


def build_corpus(seed, n_random):
    c = Corpus()
    # the `-0` matrix, then every scalar token in every scalar type
    for code in list(range(1, 15)):
        for tok in ZERO_MATRIX:
            c.add('-0 matrix', code, tok)
            c.add('-0 matrix', code, '{"amount":%s}' % tok if code == 4 else '[' + tok + ']')
    for code in list(range(1, 18)) + [20]:
        for tok in TOKENS:
            for pre, post in WRAPS:
                c.add('scalar', code, pre + tok + post)
    # valid documents and their mutations
    for code, docs in VALID.items():
        for d in docs:
            c.add('valid', code, d)
            for m in mutations(d.encode('utf-8')):
                c.add('mutation', code, m)
    # field-value substitutions
    for code, temps in TEMPLATES.items():
        for t in temps:
            for tok in TOKENS:
                c.add('field', code, t.replace('V', tok))
    # random documents and one mutation each
    rng = random.Random(seed)
    codes = [20, 21, 22, 23, 24, 25, 26]
    for _ in range(n_random):
        code = rng.choice(codes)
        d = random_value(rng, TYPES[code], 0).encode('utf-8')
        c.add('random', code, d)
        if d:
            i = rng.randrange(len(d) + 1)
            op = rng.randrange(3)
            if op == 0:
                m = d[:i]
            elif op == 1:
                m = d[:i] + bytes([rng.choice(SUBST)]) + d[i + 1:]
            else:
                m = d[:i] + bytes([rng.choice(SUBST)]) + d[i:]
            c.add('random mutation', code, m)
    return c


# --- running -----------------------------------------------------------------------------

def record(code, arbitrary, body):
    return bytes([code, 1 if arbitrary else 0]) + len(body).to_bytes(4, 'big') + body


def run_native(binary, records, chunk=20000):
    lines = []
    for i in range(0, len(records), chunk):
        part = records[i:i + chunk]
        r = subprocess.run([binary], input=b''.join(part), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if r.returncode != 0:
            sys.stderr.write(r.stderr.decode('utf-8', 'replace'))
            raise SystemExit(f'driver failed with status {r.returncode} in chunk {i // chunk}')
        out = r.stdout.split(b'\n')
        if out and out[-1] == b'':
            out.pop()
        if len(out) != len(part):
            raise SystemExit(f'driver printed {len(out)} lines for {len(part)} records')
        lines.extend(x.decode('utf-8', 'surrogateescape') for x in out)
    return lines


def error_class(line):
    if line.startswith('ok'):
        return 'ok'
    t = line[4:]
    for word in ('invalid type', 'invalid value', 'invalid length', 'missing field', 'unknown field',
                 'duplicate field', 'unknown variant'):
        if t.startswith(word):
            return word
    return 'syntax'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--kamotsu', type=Path, required=True)
    parser.add_argument('--skip-build', action='store_true')
    parser.add_argument('--seed', type=int, default=2026)
    parser.add_argument('--random', type=int, default=20000)
    parser.add_argument('--show', type=int, default=25)
    args = parser.parse_args()

    kamotsu = args.kamotsu.resolve(strict=True)
    env = dict(os.environ, XDG_CACHE_HOME=str(HERE / 'target' / 'xdg-cache'))
    if not args.skip_build:
        t0 = time.time()
        subprocess.run([kamotsu, '--package', HERE, 'build'], check=True, env=env)
        print(f'build: {time.time() - t0:.0f} s', flush=True)
    binary = HERE / 'target' / 'debug' / 'serde_typed'
    failures = []

    # 1. Rust known answers
    direct = []
    skipped = Counter()
    for case in st.CASES:
        ty, body, text = case[0], case[1], case[2]
        if len(case) != 3 or repr(ty) not in CODE:
            skipped[ty[0]] += 1
            continue
        direct.append((CODE[repr(ty)], body, text, 'oracle_selftest'))
    known = direct + [(c, b, t, 'test.rs:' + n) for c, b, t, n in KNOWN]
    recs, want, labels = [], [], []
    for code, body, text, src in known:
        for arbitrary in ((True, False) if code != 15 else (True,)):
            recs.append(record(code, arbitrary, body))
            want.append('err ' + escape(text))
            labels.append(f'known {src} {NAMES[code]} arbitrary={arbitrary} {body!r}')
    for body in NEGATIVE_ZERO:
        for arbitrary in (True, False):
            recs.append(record(9, arbitrary, body))
            want.append('ok f' + f64_hex(-0.0))
            labels.append(f'known test.rs:831 f64 arbitrary={arbitrary} {body!r}')
    got = run_native(binary, recs)
    oracle_bad = 0
    for (lab, w, g, r) in zip(labels, want, got, recs, strict=True):
        if g != w:
            failures.append((lab, w, g))
        code, arbitrary, body = r[0], r[1] == 1, r[6:]
        if expected(code, body, arbitrary) != w:
            oracle_bad += 1
            failures.append(('oracle vs ' + lab, w, expected(code, body, arbitrary)))
    print(f'known answers: {len(recs)} records ({len(direct)} oracle_selftest cases of the driver\'s exact '
          f'types, {len(KNOWN)} renamed test.rs cases, {len(NEGATIVE_ZERO)} negative zeros; both wordings): '
          f'{sum(1 for w, g in zip(want, got) if w == g)} agree with the driver, '
          f'{len(recs) - oracle_bad} with the oracle; selftest cases of other types not run: '
          + ', '.join(f'{k} {v}' for k, v in sorted(skipped.items())), flush=True)

    # 2. the generated corpus against the oracle
    t0 = time.time()
    corpus = build_corpus(args.seed, args.random)
    exp = [expected(code, body, arbitrary) for _, code, arbitrary, body in corpus.records]
    print('corpus: ' + ', '.join(f'{k} {v}' for k, v in corpus.groups.items())
          + f'; {len(corpus.records)} records; oracle {time.time() - t0:.0f} s', flush=True)
    print('-0 matrix (driver must print the same in both wordings):', flush=True)
    for code in range(1, 15):
        row = [expected(code, tok.encode(), True) for tok in ZERO_MATRIX]
        same = all(expected(code, tok.encode(), False) == r for tok, r in zip(ZERO_MATRIX, row))
        print(f'  {NAMES[code]:5} ' + ' | '.join(f'{t}: {r}' for t, r in zip(ZERO_MATRIX, row))
              + ('' if same else '  [wordings differ]'), flush=True)
    t0 = time.time()
    got = run_native(binary, [record(code, a, b) for _, code, a, b in corpus.records])
    print(f'native run: {time.time() - t0:.0f} s', flush=True)
    classes = Counter()
    per_type = Counter()
    wording = Counter()
    for (group, code, arbitrary, body), e, g in zip(corpus.records, exp, got, strict=True):
        classes[error_class(e)] += 1
        per_type[NAMES[code]] += 1
        if e != g:
            failures.append((f'{group} {NAMES[code]} arbitrary={arbitrary} {body!r}', e, g))
        elif arbitrary and e != expected(code, body, False):
            wording['differs between wordings'] += 1
    print('expected outcomes: ' + ', '.join(f'{k} {v}' for k, v in classes.most_common()), flush=True)
    print('per type: ' + ', '.join(f'{k} {v}' for k, v in per_type.items()), flush=True)
    print(f'records whose line differs between the two wordings: {wording["differs between wordings"]}',
          flush=True)
    for lab, e, g in failures[:args.show]:
        print(f'DIFF {lab}\n  expected: {e}\n  driver:   {g}')
    total = len(recs) + len(corpus.records)
    print(f'native: {total - len(failures)} of {total} records agree, {len(failures)} differences')
    if failures:
        raise SystemExit(1)
    print('all agree')


if __name__ == '__main__':
    main()
