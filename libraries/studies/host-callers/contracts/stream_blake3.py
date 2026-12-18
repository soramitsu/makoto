"""BLAKE3 reference equations for the ordinary and derive-key stream tests.

Generate the messages from the fixture parameters. The reference uses
the BLAKE3 round permutation, not a precalculated round schedule. All
integer words are little endian and the stack includes its unused slots.
"""
from itertools import groupby
from struct import pack, unpack

IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
PERMUTATION = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
MASK = 0xFFFFFFFF
CHUNK_START, CHUNK_END, PARENT, ROOT = 1, 2, 4, 8
DERIVE_CONTEXT, DERIVE_MATERIAL = 32, 64


def _rotate(x, shift):
    return (x >> shift) | ((x << (32 - shift)) & MASK)


def _compress(cv, message, counter, size, flags):
    v = [*cv, *IV[:4], counter & MASK, counter >> 32, size, flags]

    def mix(a, b, c, d, x, y):
        for word, r, s in ((x, 16, 12), (y, 8, 7)):
            v[a] = (v[a] + v[b] + word) & MASK
            v[d] = _rotate(v[d] ^ v[a], r)
            v[c] = (v[c] + v[d]) & MASK
            v[b] = _rotate(v[b] ^ v[c], s)

    for _ in range(7):
        for i in range(4):
            mix(i, i + 4, i + 8, i + 12, *message[2*i:2*i+2])
        for i in range(4):
            mix(i, 4 + (i+1) % 4, 8 + (i+2) % 4, 12 + (i+3) % 4,
                *message[8+2*i:10+2*i])
        message = tuple(message[i] for i in PERMUTATION)
    return tuple(v[i+8] ^ v[i] for i in range(8)) + tuple(v[i+8] ^ cv[i] for i in range(8))


def _array(values):
    runs = []
    for value, group in groupby(values):
        count = sum(1 for _ in group)
        runs.append(str(value) if count == 1 else f"{value};{count}")
    return "[" + ",".join(runs) + "]"


class _Stream:
    def __init__(self, key=IV, flags=0):
        self.key = self.cv = key
        self.flags = flags
        self.block = bytearray()
        self.blocks = self.chunk = self.depth = 0
        self.stack = [(0,) * 8] * 54

    def _words(self):
        return unpack("<16I", self.block.ljust(64, b"\0"))

    def _leaf(self, end):
        flags = self.flags | (CHUNK_START if self.blocks == 0 else 0)
        return self.cv, self._words(), self.chunk, len(self.block), flags | end

    def _parent(self, index, right):
        return self.key, self.stack[index] + right, 0, 64, self.flags | PARENT

    def push(self, byte):
        # Delay the last block until the next byte establishes its status.
        if len(self.block) == 64:
            if self.blocks == 15:
                value = _compress(*self._leaf(CHUNK_END))[:8]
                # Merge each completed pair of equally sized subtrees.
                size = 1
                while self.chunk & size:
                    self.depth -= 1
                    value = _compress(*self._parent(self.depth, value))[:8]
                    size <<= 1
                self.stack[self.depth] = value
                self.depth += 1
                self.chunk += 1
                self.cv = self.key
                self.blocks = 0
            else:
                self.cv = _compress(*self._leaf(0))[:8]
                self.blocks += 1
            self.block.clear()
        self.block.append(byte)

    def xof(self, size):
        node = self._leaf(CHUNK_END)
        for index in reversed(range(self.depth)):
            node = self._parent(index, _compress(*node)[:8])
        cv, message, _, length, flags = node
        blocks = (
            pack("<16I", *_compress(cv, message, counter, length, flags | ROOT))
            for counter in range((size + 63) // 64)
        )
        return b"".join(blocks)[:size]

    def render(self):
        stack = _array(word for cv in self.stack for word in cv)
        return (f"({_array(self.key)},{self.flags},{_array(self.cv)},{_array(self._words())},"
                f"{len(self.block)},{self.blocks},{self.chunk},{stack},{self.depth})")


def _digest(data, flags=0):
    stream = _Stream(flags=flags)
    for byte in data:
        stream.push(byte)
    return stream.xof(32)


def equations() -> dict[str, set[str]]:
    """Reconstruct each call and its result, including mutable outputs."""
    message = bytes(i % 251 for i in range(8193))
    context = b"iroha 2026-09-30 world-state lthash16 element v1"
    key = unpack("<8I", _digest(context, DERIVE_CONTEXT))
    stream = _Stream(key, DERIVE_MATERIAL)
    initial = stream.render()
    pushes, hashes, outputs = set(), set(), set()

    def finish(before):
        after = stream.xof(len(before))
        outputs.add(f"({stream.render()},{_array(before)}) => ((),{_array(after)})")
        return after

    def hash_case(data, used):
        answer = f"Some({_array(_digest(data[:used]))})" if used <= len(data) else "None"
        hashes.add(f"({_array(data)},{used}) => ({answer})")

    previous = finish(bytes(2048))
    hash_case(previous, len(previous))
    before = initial
    for byte in message[:3073]:
        stream.push(byte)
        after = stream.render()
        pushes.add(f"({before},{byte}) => (true,{after})")
        before = after
    tree = finish(previous)
    hash_case(tree, len(tree))
    finish(bytes(67))
    finish(b"")
    for used in (0, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 3073, 8193, 8194):
        hash_case(message, used)
    return {
        "blake3::start_derive": {f"({_array(context)}) => ({initial})"},
        "blake3::push": pushes,
        "blake3::finish_xof": outputs,
        "blake3::hash": hashes,
    }
