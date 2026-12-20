"""Prints the `example` block of json_message.spec.mkt: each positive example
states the exact bytes it leaves in its buffer, taken from serde_oracle.py
(so `test` can tell whether the code writes them: no "differs" note).

Run: python3.12 -I conformance/message/gen_examples.py
"""
import struct
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import serde_oracle as so  # noqa: E402

def arr(bs):
    return '[' + ', '.join(str(b) for b in bs) + ']'

def blit(b):
    out = []
    for x in b:
        if x == 0x22: out.append('\\"')
        elif x == 0x5c: out.append('\\\\')
        elif 0x20 <= x < 0x7f: out.append(chr(x))
        else: out.append('\\x%02x' % x)
    return 'b"' + ''.join(out) + '"'

def pos(name, args_before, text, cap=None, at=0, args_after=''):
    t = text.encode()
    cap = len(t) + at if cap is None else cap
    before = [0] * cap
    after = before[:]
    after[at:at + len(t)] = t
    mid = f'{arr(before)} => {arr(after)}'
    a = ', '.join(x for x in [args_before, mid] if x)
    return f'example {name}({a}{args_after}) == {at + len(t)};'

ex = []
T = so.TEXT
ex.append(pos('code_text', '32', T['EofWhileParsingList'], args_after=', 0'))
ex.append('example code_text(31, [0, 0, 0] => [0, 0, 0], 0) != 1;')
ex.append('example line_of(b"a\\nb\\n", 3) == 2;')
ex.append('example line_of(b"a\\nb", 3) != 0;')
ex.append('example column_of(b"a\\nbc", 4) == 2;')
ex.append('example column_of(b"ab", 1) != 2;')
d = so.De(b'[\n1'); l, c = d.position_of_index(2)
ex.append(pos('put_position', 'b"[\\n1", 2', ' at line %d column %d' % (l, c), args_after=', 0'))
ex.append('example put_position(b"", 0, [0, 0, 0] => [0, 0, 0], 0) != 4;')
d = so.De(b'[1,'); l, c = d.position_of_index(3)
ex.append(pos('syntax_message', 'b"[1,", 35, 3', T['EofWhileParsingValue'] + ' at line %d column %d' % (l, c), args_after=', 0'))
ex.append('example syntax_message(b"[1,", 60, 3, [0, 0] => [0, 0], 0) != 1;')
ex.append('example put_text([0, 0, 0] => [104, 105, 0], 0, b"hi") == 2;')
ex.append('example put_text([0, 0, 0] => [0, 0, 0], 0, b"") != 1;')
ex.append(pos('put_u64', '', str(2**64 - 1), args_after=', 0, 18446744073709551615').replace('put_u64(, ', 'put_u64('))
ex.append('example put_u64([0, 0] => [0, 0], 0, 7) != 2;')
ex.append(pos('put_i64', '', str(-2**63), args_after=', 0, -9223372036854775808').replace('put_i64(, ', 'put_i64('))
ex.append('example put_i64([0, 0, 0] => [0, 0, 0], 0, -1) != 4;')
u = so.Unexpected('Str', 'a"b').display()
ex.append(pos('put_unexpected', '', u, args_after=', 0, 5, 0, b"a\\"b"').replace('put_unexpected(, ', 'put_unexpected('))
bits15 = struct.unpack('<Q', struct.pack('<d', 1.5))[0]
u = so.Unexpected('Float', 1.5).display()
ex.append(pos('put_unexpected', '', u, at=1, args_after=f', 1, 4, {bits15}, b""').replace('put_unexpected(, ', 'put_unexpected('))
ex.append('example put_unexpected([0, 0] => [0, 0], 0, 20, 0, b"") != 1;')
m = so.invalid_type(so.Unexpected('Unsigned', 5), 'a string').msg
ex.append(pos('invalid_type', '', m, args_after=', 0, 2, 5, b"", b"a string"').replace('invalid_type(, ', 'invalid_type('))
ex.append('example invalid_type([0, 0] => [0, 0], 0, 0, 0, b"", b"x") != 1;')
m = so.invalid_value(so.Unexpected('Str', 'x'), 'a uuid').msg
ex.append(pos('invalid_value', '', m, args_after=', 0, 5, 0, b"x", b"a uuid"').replace('invalid_value(, ', 'invalid_value('))
ex.append('example invalid_value([0, 0] => [0, 0], 0, 1, 2, b"", b"x") != 1;')
m = so.invalid_length(2, 'a tuple of size 3').msg
ex.append(pos('invalid_length', '', m, args_after=', 0, 2, b"a tuple of size 3"').replace('invalid_length(, ', 'invalid_length('))
ex.append('example invalid_length([0, 0] => [0, 0], 0, 2, b"x") != 3;')
m = so.missing_field('id').msg
ex.append(pos('missing_field', '', m, args_after=', 0, b"id"').replace('missing_field(, ', 'missing_field('))
ex.append('example missing_field([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0, b"id") != 17;')
m = so.duplicate_field('id').msg
ex.append(pos('duplicate_field', '', m, args_after=', 0, b"id"').replace('duplicate_field(, ', 'duplicate_field('))
ex.append('example duplicate_field([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0, b"id") != 19;')
m = so.one_of(['a', 'b', 'c'])
ex.append(pos('one_of', '', m, args_after=', 0, b"a\\x00b\\x00c"').replace('one_of(, ', 'one_of('))
ex.append('example one_of([0, 0] => [0, 0], 0, b"") != 1;')
m = so.unknown_field('x', ['a', 'b']).msg
ex.append(pos('unknown_field', '', m, args_after=', 0, b"x", b"a\\x00b"').replace('unknown_field(, ', 'unknown_field('))
ex.append('example unknown_field([0, 0] => [0, 0], 0, b"x", b"") != 3;')
m = so.unknown_variant('Dog', []).msg
ex.append(pos('unknown_variant', '', m, args_after=', 0, b"Dog", b""').replace('unknown_variant(, ', 'unknown_variant('))
ex.append('example unknown_variant([0, 0] => [0, 0], 0, b"Dog", b"") != 3;')
ex.append(pos('custom_message', 'b"bad at line 3 column 04", b"", 0', 'bad at line 3 column 4', args_after=', 0'))
d = so.De(b'{\n}'); l, c = d.position_of_index(2)
ex.append(pos('custom_message', 'b"oops", b"{\\n}", 2', 'oops at line %d column %d' % (l, c), args_after=', 0'))
ex.append('example custom_message(b"x", b"", 0, [0, 0] => [0, 0], 0) != 3;')
print('\n'.join(ex))
