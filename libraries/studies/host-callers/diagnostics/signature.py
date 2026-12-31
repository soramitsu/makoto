"""Compact signature frames for the compiled comparisons of wire readers."""
import struct


def compact(n):
    out = bytearray()
    while n >= 128:
        out.append(128 | (n & 127))
        n >>= 7
    return bytes(out) + bytes([n])


def encode(signature):
    body = struct.pack("<Q", len(signature)) + b"".join(bytes([1, b]) for b in signature)
    return compact(len(body)) + body


def vectors():
    original = bytes((157 * i + 3) % 256 for i in range(64))
    wire = encode(original)
    for signature in (bytes(64), original, bytes([255]) * 64, original[::-1]):
        yield encode(signature), signature
    for n in (0, 1, 59, 60, 63, 65, 128):
        yield encode(bytes(n)), None
    for n in range(len(wire)):
        yield wire[:n], None
    yield wire + b"\0", None
    # Equivalent value in a nonminimal length prefix.
    yield b"\x88\x81\x00" + wire[2:], None
    # Changes to the outer length or the fixed count invalidate this record.
    for i in range(10):
        for mask in (1, 128):
            damaged = bytearray(wire)
            damaged[i] ^= mask
            yield bytes(damaged), None
    for i in range(64):
        for marker in (0, 2, 128, 255):
            damaged = bytearray(wire)
            damaged[10 + 2 * i] = marker
            yield bytes(damaged), None
        # Each value byte is opaque and must be preserved, including high bits.
        changed = bytearray(original)
        changed[i] ^= 128
        yield encode(changed), bytes(changed)
