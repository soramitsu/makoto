"""Independent proto3 wire codec used as the reference for the Makoto `prost` library.

Standard library only. The decoding rules follow the Rust `prost` crate 0.14
(`encoding/varint.rs`, `encoding.rs`), with the two refusals the Makoto library
documents: groups (wire types 3 and 4) are refused instead of skipped, and the
optional `canonical` rule refuses a varint of two or more bytes that ends in a
zero byte (Kasumi's strict client traversal).

Error kinds are the names of `prost::WireError`.
"""

MAX_FIELD = (1 << 29) - 1
U64 = (1 << 64) - 1


class WireError(Exception):
    def __init__(self, kind):
        super().__init__(kind)
        self.kind = kind


def read_varint(buf, pos, end, canonical=False):
    """Returns (value, next). `buf[pos..end)` is the readable window."""
    i = pos
    while i < end and i - pos < 10 and buf[i] >= 128:
        i += 1
    if i == end:
        raise WireError("Truncated")
    if i - pos == 10:
        raise WireError("VarintOverflow")
    if canonical and i > pos and buf[i] == 0:
        raise WireError("NonCanonical")
    value = 0
    for k in range(i, pos - 1, -1):
        value = value * 128 + (buf[k] & 127)
    if value > U64:
        raise WireError("VarintOverflow")
    return value, i + 1


def prost_decode_varint(buf):
    """A literal transcription of prost's `decode_varint_slow` for cross-checking."""
    value = 0
    for count in range(min(10, len(buf))):
        byte = buf[count]
        value |= (byte & 0x7F) << (count * 7)
        if byte <= 0x7F:
            if count == 9 and byte >= 0x02:
                raise WireError("VarintOverflow")
            return value & U64, count + 1
    raise WireError("Truncated" if len(buf) < 10 else "VarintOverflow")


def encode_varint(v):
    assert 0 <= v <= U64
    out = bytearray()
    while v >= 128:
        out.append((v & 127) | 128)
        v >>= 7
    out.append(v)
    return bytes(out)


def varint_len(v):
    return len(encode_varint(v))


def zigzag(n, bits=64):
    return (n << 1) ^ (n >> (bits - 1)) if n < 0 else n << 1


def unzigzag(u):
    return (u >> 1) ^ -(u & 1)


def key(number, wire_type):
    return encode_varint(number * 8 + wire_type)


def read_fixed(buf, pos, end, width):
    if end - pos < width:
        raise WireError("Truncated")
    return int.from_bytes(buf[pos:pos + width], "little"), pos + width


def read_field(buf, pos, end, canonical=False):
    """Returns (number, wire_type, value, start, stop, next) like `prost::read_field`."""
    k, p = read_varint(buf, pos, end, canonical)
    if k > 0xFFFFFFFF:
        raise WireError("InvalidKey")
    wire_type = k % 8
    number = k // 8
    if wire_type in (3, 4, 6, 7):
        raise WireError("WireType")
    if number == 0:
        raise WireError("FieldNumber")
    start = p
    if wire_type == 0:
        v, p = read_varint(buf, p, end, canonical)
        return number, 0, v, start, p, p
    if wire_type == 5:
        v, p = read_fixed(buf, p, end, 4)
        return number, 5, v, start, p, p
    if wire_type == 1:
        v, p = read_fixed(buf, p, end, 8)
        return number, 1, v, start, p, p
    n, p = read_varint(buf, p, end, canonical)
    if n > end - p:
        raise WireError("LengthOverrun")
    return number, 2, n, p, p + n, p + n


def fields(buf, start=0, end=None, canonical=False):
    end = len(buf) if end is None else end
    out = []
    p = start
    while p < end:
        f = read_field(buf, p, end, canonical)
        out.append(f[:5])
        p = f[5]
    return out


def utf8_valid(b):
    try:
        bytes(b).decode("utf-8", errors="strict")
        return True
    except UnicodeDecodeError:
        return False


def count_packed_varints(buf, start, end, canonical=False):
    p = start
    n = 0
    while p < end:
        _, p = read_varint(buf, p, end, canonical)
        n += 1
    return n


# Encoders --------------------------------------------------------------------------

def varint_field(number, v):
    return key(number, 0) + encode_varint(v)


def fixed32_field(number, v):
    return key(number, 5) + v.to_bytes(4, "little")


def fixed64_field(number, v):
    return key(number, 1) + v.to_bytes(8, "little")


def len_field(number, payload):
    return key(number, 2) + encode_varint(len(payload)) + bytes(payload)


def packed_varints(number, values):
    if not values:
        return b""
    payload = b"".join(encode_varint(v) for v in values)
    return len_field(number, payload)
