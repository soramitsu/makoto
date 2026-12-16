"""Compare a generated BLAKE2 C implementation with Python hashlib.

Use the module JSON emitted by makotoc and the original test source.
This runtime comparison is independent of the Makoto proof obligations.
"""
from collections import Counter
import ctypes as ct
from hashlib import blake2b, blake2s
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    sys.exit("enable Python assertions")

u8, u64 = ct.c_uint8, ct.c_uint64
ptr = ct.POINTER
Field = u8 * 16
MAX = (1 << 64) - 1
counts = Counter()


class Slice(ct.Structure):
    _fields_ = [('data', ptr(u8)), ('length', u64)]


class Stream(ct.Structure):
    _fields_ = [('h', u64 * 8), ('words', u64 * 16), ('count', u64)]


class Stream512(ct.Structure):
    _fields_ = [('inner', Stream)]


class Buffer:
    """Give both inputs and outputs independent backing storage and guards."""

    def __init__(self, data):
        self.initial = b'\x58' + data + b'\x97'
        self.raw = (u8 * len(self.initial)).from_buffer_copy(self.initial)
        self.slice = Slice(ct.cast(ct.byref(self.raw, 1), ptr(u8)), len(data))
        self.metadata = bytes(self.slice)

    def check(self, value=None):
        assert bytes(self.slice) == self.metadata
        reference = self.initial if value is None else b'\x58' + value + b'\x97'
        assert bytes(self.raw) == reference, (bytes(self.raw).hex(), reference.hex())


def bind(lib, name, result, *args):
    fn = getattr(lib, 'makoto_6blake2_6blake2_' + name)
    fn.argtypes, fn.restype = args, result
    return fn


def check_digest(label, expected, fn, *args):
    dest = Buffer(b'\xce' * len(expected))
    assert fn(*args, dest.slice) == 1, label
    dest.check(expected)
    counts[label] += 1


def check_invalid(width, fn, *args):
    dest = Buffer(b'\x55' * width)
    assert fn(*args, dest.slice) == 0
    dest.check()
    counts['refused output unchanged'] += 1


def payload(size):
    # Byte order and block position both vary, including zero and high bytes.
    return bytes((i * 37 ^ (i >> 7) + (i >> 5) ^ i * i * 6) & 255 for i in range(size))


LENGTHS = (0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 126, 127,
           128, 129, 130, 191, 192, 193, 255, 256, 257, 383, 384, 385, 389, 1001, 4096)


def pinned_vectors(lib, source):
    """Read every literal expected digest from the pinned test functions."""
    tests = dict(re.findall(r'^#\[test\]\nfn (\w+)\(\) \{(.*?)^}', source, re.M | re.S))

    def literal(test, label):
        arrays = re.findall(label + r'\s*=\s*\[([^]]+)\];', tests[test])
        assert len(arrays) == 1, (test, label)
        return bytes(int(n.strip(), 0) for n in arrays[0].strip().rstrip(',').split(','))

    def check(vector, reference, fn, *args):
        assert vector == reference, (vector.hex(), reference.hex())
        check_digest('blake2 pinned vectors', vector, fn, *args)

    full = bind(lib, 'blake2b', u8, ptr(Slice), ptr(Slice))
    for i, (size, width) in enumerate(((0, 32), (3, 64), (127, 32), (128, 32), (129, 32), (256, 1))):
        data = b'a' * size
        source = Buffer(data)
        expected = literal('output_width_and_block_boundaries', rf'let expected{i}: \[u8; {width}\]')
        check(expected, blake2b(data, digest_size=width).digest(), full, source.slice)
        source.check()

    small = bind(lib, 'blake2s256_into', u8, ptr(Slice), ptr(Slice))
    for data in (b'', b'abc', *(b'\xa5' * n for n in (63, 64, 65, 128))):
        source = Buffer(data)
        expected = literal('blake2s_block_and_finalization_boundaries', rf'assert digest{len(data)}\s*=')
        check(expected, blake2s(data).digest(), small, source.slice)
        source.check()

    person = b'Iroha-PlonkVK-v2'
    state = bind(lib, 'start512_personal', Stream512, ptr(Field))(Field.from_buffer_copy(person))
    append = bind(lib, 'update512', u8, ptr(Stream512), ptr(Slice), u64, u64)
    finish = bind(lib, 'finish512_into', u8, ptr(Stream512), ptr(Slice))
    source = Buffer(b'abc')
    before = bytes(state)
    assert not append(state, source.slice, 0, 4) and bytes(state) == before
    assert append(state, source.slice, 0, 1) and append(state, source.slice, 1, 3)
    expected = literal('personalized_512_digest_and_range_rollback', r'let expected: \[u8; 64\]')
    check(expected, blake2b(b'abc', person=person).digest(), finish, state)
    source.check()

    person = b'PIPA-v2-CircDesc'
    state = bind(lib, 'start_personal', Stream, ptr(Field))(Field.from_buffer_copy(person))
    append = bind(lib, 'update', u8, ptr(Stream), ptr(Slice), u64, u64)
    push = bind(lib, 'push', u8, ptr(Stream), u8)
    finish = bind(lib, 'finish_into', u8, ptr(Stream), ptr(Slice))
    test = 'personalized_256_resumes_after_a_full_block'
    expected = literal(test, r'let empty_expected: \[u8; 32\]')
    check(expected, blake2b(b'', person=person, digest_size=32).digest(), finish, state)
    data = bytes(range(129))
    source = Buffer(data)
    assert append(state, source.slice, 0, 128) and push(state, data[128])
    expected = literal(test, r'let expected: \[u8; 32\]')
    check(expected, blake2b(data, person=person, digest_size=32).digest(), finish, state)
    source.check()


def one_shot(lib):
    s256 = bind(lib, 'blake2s256_into', u8, ptr(Slice), ptr(Slice))
    full = bind(lib, 'blake2b', u8, ptr(Slice), ptr(Slice))
    prefix = bind(lib, 'blake2b_prefix', u8, ptr(Slice), u64, ptr(Slice))
    for size in LENGTHS:
        data = payload(size)
        source = Buffer(data)
        longer = Buffer(data + b'\x00trailing bytes\xff')
        check_digest('blake2s', blake2s(data).digest(), s256, source.slice)
        for width in range(1, 65):
            reference = blake2b(data, digest_size=width).digest()
            check_digest('blake2b', reference, full, source.slice)
            check_digest('blake2b_prefix', reference, prefix, longer.slice, size)
        for width in (0, 65, 128):
            check_invalid(width, full, source.slice)
            check_invalid(width, prefix, source.slice, size)
        for excess in (size + 1, MAX):
            check_invalid(64, prefix, source.slice, excess)
        for width in (0, 31, 33, 64):
            check_invalid(width, s256, source.slice)
        source.check()
        longer.check()


def stream(lib, width):
    label = 'blake2b-' + str(width * 8)
    cls, digits = (Stream, '') if width == 32 else (Stream512, '512')
    start = bind(lib, 'start' + digits, cls)
    personalized = bind(lib, 'start' + digits + '_personal', cls, ptr(Field))
    push = bind(lib, 'push' + digits, u8, ptr(cls), u8)
    update = bind(lib, 'update' + digits, u8, ptr(cls), ptr(Slice), u64, u64)
    finish = bind(lib, 'finish' + digits + '_into', u8, ptr(cls), ptr(Slice))

    def inner(state):
        return state if cls is Stream else state.inner

    # Changing a single personalization bit should change only the
    # corresponding bit in the last two little-endian chaining words.
    for bit in range(128):
        person = (1 << bit).to_bytes(16, 'little')
        field = Field.from_buffer_copy(person)
        expected = start()
        inner(expected).h[6 + bit // 64] ^= 1 << (bit % 64)
        state = personalized(field)
        assert bytes(field) == person and bytes(state) == bytes(expected), (label, bit)
        empty = blake2b(digest_size=width, person=person).digest()
        check_digest(label + ' personalization', empty, finish, state)
        assert bytes(state) == bytes(expected), (label, bit)

    for person in (None, bytes(16), b'Iroha-PlonkVK-v2', b'PIPA-v2-CircDesc', bytes(range(16)), bytes(range(255, 239, -1))):
        field = Field.from_buffer_copy(person or bytes(16))

        def fresh():
            return start() if person is None else personalized(field)

        def digest(data):
            return blake2b(data, digest_size=width, person=person or b'').digest()

        def check_finish(state, data):
            assert inner(state).count == len(data)
            # A nonempty exact multiple keeps the last *full* block pending.
            offset = ((len(data) - 1) // 128) * 128 if data else 0
            pending = b''.join(word.to_bytes(8, 'little') for word in inner(state).words)
            assert pending == data[offset:].ljust(128, b'\0'), (label, len(data))
            counts['pending blocks'] += 1
            old = bytes(state)
            check_digest(label + ' stream', digest(data), finish, state)
            assert old == bytes(state)

        for size in LENGTHS:
            data = payload(size)
            source = Buffer(b'\xfa' + data + b'\x7f')
            pushed = fresh()
            for byte in data:
                assert push(pushed, byte) == 1
            check_finish(pushed, data)
            # Fork and finish every prefix near every block boundary. An
            # independently computed digest checks the resumed branch too.
            joins = {0, 1, 7, 8, size // 2, size}
            for boundary in range(128, size + 1, 128):
                joins.update((boundary - 1, boundary, boundary + 1))
            for cut in sorted(c for c in joins if c <= size):
                state = fresh()
                assert update(state, source.slice, 1, 1 + cut) == 1
                check_finish(state, data[:cut])
                forked = cls.from_buffer_copy(state)
                assert push(forked, 0xE2) == 1
                check_finish(forked, data[:cut] + b'\xe2')
                assert update(state, source.slice, 1 + cut, 1 + size) == 1
                check_finish(state, data)
                assert bytes(pushed) == bytes(state)
                counts['range joins equal pushes'] += 1
            source.check()
        assert bytes(field) == (person or bytes(16))

    source = Buffer(payload(257))
    for available in (0, 1, 2, 127, 128, 129, 255, 256):
        state = start()
        inner(state).count = MAX - available
        before = bytes(state)
        for first, last in ((1, 0), (0, 258), (258, 258), (0, MAX), (MAX, 0), (0, available + 1)):
            assert update(state, source.slice, first, last) == 0
            assert bytes(state) == before
            counts['range refused unchanged'] += 1
        assert update(state, source.slice, 1, available + 1) == 1
        assert inner(state).count == MAX
        full = bytes(state)
        assert push(state, 7) == 0
        assert bytes(state) == full
        assert update(state, source.slice, 257, 257) == 1
        assert bytes(state) == full
        counts['exact capacity, saturated push and empty range'] += 1
        for invalid in (0, width - 1, width + 1):
            check_invalid(invalid, finish, state)
        assert bytes(state) == full
    source.check()


def main():
    unit = json.loads(Path(sys.argv[1]).read_text())
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / 'blake2.c'
        compiled = Path(temp) / 'blake2.so'
        source.write_text(unit['source'])
        subprocess.run(['cc', '-std=c11', '-O2', '-fPIC', '-dynamiclib' if sys.platform == 'darwin' else '-shared',
                        str(source), '-o', str(compiled)], check=True)
        lib = ct.CDLL(str(compiled))
        if len(sys.argv) >= 3:
            pinned_vectors(lib, Path(sys.argv[2]).read_text(encoding='utf-8'))
        one_shot(lib)
        stream(lib, 32)
        stream(lib, 64)
    counts['hashlib comparisons'] = sum(v for k, v in counts.items() if k.startswith('blake2'))
    assert counts['hashlib comparisons'] == (17344 if len(sys.argv) >= 3 else 17329)
    assert counts['pending blocks'] == 12816
    print(json.dumps(counts, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
