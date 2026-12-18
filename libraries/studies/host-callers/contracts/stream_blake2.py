"""Independent BLAKE2b-256 stream equations for the block-join test.

Compute the state of each prefix from its bytes, retaining the final block
even when it is full. Check the digest of every such state with hashlib
before emitting the finite push and range-update contracts.
"""
from functools import lru_cache
from hashlib import blake2b
from itertools import groupby
from struct import pack, unpack


_MASK = (1 << 64) - 1
_IV = (
    0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
    0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179,
)
# RFC 7693 section 2.7, one permutation per round, cycling after ten.
_SIGMA = (
    (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15),
    (14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3),
    (11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4),
    (7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8),
    (9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13),
    (2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9),
    (12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11),
    (13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10),
    (6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5),
    (10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0),
)


def _rotate(word, bits):
    return (word >> bits) | ((word << (64 - bits)) & _MASK)


def _compress(chain, block, count, final=False):
    v = list(chain + _IV)
    v[12] ^= count & _MASK
    v[13] ^= count >> 64
    if final:
        v[14] ^= _MASK

    def mix(a, b, c, d, x, y):
        for word, first, second in ((x, 32, 24), (y, 16, 63)):
            v[a] = (v[a] + v[b] + word) & _MASK
            v[d] = _rotate(v[d] ^ v[a], first)
            v[c] = (v[c] + v[d]) & _MASK
            v[b] = _rotate(v[b] ^ v[c], second)

    for r in range(12):
        words = [block[j] for j in _SIGMA[r % 10]]
        for i in range(4):
            mix(i, 4 + i, 8 + i, 12 + i, words[2*i], words[2*i + 1])
        for i in range(4):
            mix(i, 4 + (i+1) % 4, 8 + (i+2) % 4, 12 + (i+3) % 4,
                words[8 + 2*i], words[9 + 2*i])
    return tuple(chain[i] ^ v[i] ^ v[i+8] for i in range(8))


def _array(items):
    parts = []
    for value, run in groupby(items):
        n = sum(1 for _ in run)
        parts.append(f"{value};{n}" if n > 1 else str(value))
    return "[" + ",".join(parts) + "]"


@lru_cache(maxsize=512)
def _state(message):
    # Unkeyed, fanout 1, depth 1, 32 output bytes.
    chain = (_IV[0] ^ 0x01010020, *_IV[1:])
    boundary = max(0, (len(message) - 1) // 128) * 128
    for pos in range(0, boundary, 128):
        block = unpack("<16Q", message[pos:pos+128])
        chain = _compress(chain, block, pos + 128)
    pending = unpack("<16Q", message[boundary:].ljust(128, b"\x00"))
    final = _compress(chain, pending, len(message), final=True)
    if pack("<8Q", *final)[:32] != blake2b(message, digest_size=32).digest():
        raise ValueError(f"BLAKE2b-256 reference mismatch for {len(message)} bytes")
    return _array(chain), _array(pending)


def _snapshot(message, counter=None):
    chain, pending = _state(message)
    count = len(message) if counter is None else counter
    return f"({chain},{pending},{count})"


def equations() -> dict[str, set[str]]:
    """Return distinct stream transitions at the original byte and range calls."""
    data = bytes((17*i + 9) % 256 for i in range(390))
    source = _array(data)
    pushes, updates = set(), set()
    message = data[4:389]
    for i, byte in enumerate(message):
        before = _snapshot(message[:i])
        after = _snapshot(message[:i+1])
        pushes.add(f"({before},{byte}) => (true,{after})")

    def update(prefix, start, end, counter=None):
        before = _snapshot(prefix, counter)
        count = len(prefix) if counter is None else counter
        ok = 0 <= start <= end <= len(data) and end - start <= _MASK - count
        if ok:
            if count != len(prefix):
                raise ValueError("A nonstandard counter is only used in the overflow case")
            prefix += data[start:end]
        after = _snapshot(prefix) if ok else before
        updates.add(f"({before},{source},{start},{end}) => ({str(ok).lower()},{after})")
        return prefix

    for split in (4, 5, 11, 131, 132, 133, 259, 260, 261, 388, 389):
        prefix = update(b"", 4, split)
        prefix = update(prefix, split, split)
        prefix = update(prefix, split, 389)
        prefix = update(prefix, 8, 7)
        prefix = update(prefix, 4, 391)
        if prefix != message:
            raise ValueError(f"Range partition mismatch at {split}")
    update(b"", 3, 5, _MASK - 1)
    return {"blake2::push": pushes, "blake2::update": updates}
