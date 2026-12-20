"""Independent reference for HPACK (RFC 7541) and HTTP/2 framing (RFC 9113).

Standard library only. Written separately from the Makoto implementation and with a
different decoding strategy (a dictionary of codes rather than canonical code ranges), so
that the two can be compared on random and malformed input.

The Huffman code is given by its 257 code lengths (RFC 7541 Appendix B). The code is
canonical, so the lengths determine every code; `check_table` verifies that the derived
code is complete (Kraft sum exactly 1) and reproduces RFC 7541 Appendix C.4.
"""

from fractions import Fraction

# RFC 7541 Appendix B: code length in bits of symbols 0..255 and EOS (256).
HUFFMAN_LENGTHS = [
    13, 23, 28, 28, 28, 28, 28, 28, 28, 24, 30, 28, 28, 30, 28, 28,
    28, 28, 28, 28, 28, 28, 30, 28, 28, 28, 28, 28, 28, 28, 28, 28,
    6, 10, 10, 12, 13, 6, 8, 11, 10, 10, 8, 11, 8, 6, 6, 6,
    5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 8, 15, 6, 12, 10,
    13, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8, 13, 19, 13, 14, 6,
    15, 5, 6, 5, 6, 5, 6, 6, 6, 5, 7, 7, 6, 6, 6, 5,
    6, 7, 6, 5, 5, 6, 7, 7, 7, 7, 7, 15, 11, 14, 13, 28,
    20, 22, 20, 20, 22, 22, 22, 23, 22, 23, 23, 23, 23, 23, 24, 23,
    24, 24, 22, 23, 24, 23, 23, 23, 23, 21, 22, 23, 22, 23, 23, 24,
    22, 21, 20, 22, 22, 23, 23, 21, 23, 22, 22, 24, 21, 22, 23, 23,
    21, 21, 22, 21, 23, 22, 23, 23, 20, 22, 22, 22, 23, 22, 22, 23,
    26, 26, 20, 19, 22, 23, 22, 25, 26, 26, 26, 27, 27, 26, 24, 25,
    19, 21, 26, 27, 27, 26, 27, 24, 21, 21, 26, 26, 28, 27, 27, 27,
    20, 24, 20, 21, 22, 21, 21, 23, 22, 22, 25, 25, 24, 24, 26, 23,
    26, 27, 26, 26, 27, 27, 27, 27, 27, 28, 27, 27, 27, 27, 27, 26,
    30,
]
EOS = 256


def canonical_codes(lengths):
    """Assign canonical codes: by length, then by symbol."""
    order = sorted(range(len(lengths)), key=lambda s: (lengths[s], s))
    codes = [0] * len(lengths)
    code = 0
    prev = lengths[order[0]]
    for i, sym in enumerate(order):
        if i:
            code = (code + 1) << (lengths[sym] - prev)
            prev = lengths[sym]
        codes[sym] = code
    return codes


HUFFMAN_CODES = canonical_codes(HUFFMAN_LENGTHS)
_DECODE = {(HUFFMAN_LENGTHS[s], HUFFMAN_CODES[s]): s for s in range(257)}


class HpackError(Exception):
    pass


def huffman_encode(data):
    bits = 0
    nbits = 0
    out = bytearray()
    for b in data:
        bits = (bits << HUFFMAN_LENGTHS[b]) | HUFFMAN_CODES[b]
        nbits += HUFFMAN_LENGTHS[b]
        while nbits >= 8:
            nbits -= 8
            out.append((bits >> nbits) & 0xFF)
            bits &= (1 << nbits) - 1
    if nbits:
        out.append(((bits << (8 - nbits)) | ((1 << (8 - nbits)) - 1)) & 0xFF)
    return bytes(out)


def huffman_decode(data):
    out = bytearray()
    code = 0
    length = 0
    for byte in data:
        for k in range(7, -1, -1):
            code = (code << 1) | ((byte >> k) & 1)
            length += 1
            sym = _DECODE.get((length, code))
            if sym is not None:
                if sym == EOS:
                    raise HpackError("EOS in string")
                out.append(sym)
                code = 0
                length = 0
            elif length > 30:
                raise HpackError("bad code")
    if length > 7:
        raise HpackError("padding longer than 7 bits")
    if code != (1 << length) - 1:
        raise HpackError("padding is not EOS prefix")
    return bytes(out)


STATIC_TABLE = [
    (b":authority", b""),
    (b":method", b"GET"),
    (b":method", b"POST"),
    (b":path", b"/"),
    (b":path", b"/index.html"),
    (b":scheme", b"http"),
    (b":scheme", b"https"),
    (b":status", b"200"),
    (b":status", b"204"),
    (b":status", b"206"),
    (b":status", b"304"),
    (b":status", b"400"),
    (b":status", b"404"),
    (b":status", b"500"),
    (b"accept-charset", b""),
    (b"accept-encoding", b"gzip, deflate"),
    (b"accept-language", b""),
    (b"accept-ranges", b""),
    (b"accept", b""),
    (b"access-control-allow-origin", b""),
    (b"age", b""),
    (b"allow", b""),
    (b"authorization", b""),
    (b"cache-control", b""),
    (b"content-disposition", b""),
    (b"content-encoding", b""),
    (b"content-language", b""),
    (b"content-length", b""),
    (b"content-location", b""),
    (b"content-range", b""),
    (b"content-type", b""),
    (b"cookie", b""),
    (b"date", b""),
    (b"etag", b""),
    (b"expect", b""),
    (b"expires", b""),
    (b"from", b""),
    (b"host", b""),
    (b"if-match", b""),
    (b"if-modified-since", b""),
    (b"if-none-match", b""),
    (b"if-range", b""),
    (b"if-unmodified-since", b""),
    (b"last-modified", b""),
    (b"link", b""),
    (b"location", b""),
    (b"max-forwards", b""),
    (b"proxy-authenticate", b""),
    (b"proxy-authorization", b""),
    (b"range", b""),
    (b"referer", b""),
    (b"refresh", b""),
    (b"retry-after", b""),
    (b"server", b""),
    (b"set-cookie", b""),
    (b"strict-transport-security", b""),
    (b"transfer-encoding", b""),
    (b"user-agent", b""),
    (b"vary", b""),
    (b"via", b""),
    (b"www-authenticate", b""),
]


def encode_int(value, prefix, first=0):
    limit = (1 << prefix) - 1
    if value < limit:
        return bytes([first | value])
    out = bytearray([first | limit])
    value -= limit
    while value >= 128:
        out.append((value % 128) + 128)
        value //= 128
    out.append(value)
    return bytes(out)


def decode_int(buf, pos, prefix):
    if pos >= len(buf):
        raise HpackError("truncated integer")
    limit = (1 << prefix) - 1
    value = buf[pos] & limit
    pos += 1
    if value < limit:
        return value, pos
    shift = 0
    for _ in range(5):
        if pos >= len(buf):
            raise HpackError("truncated integer")
        b = buf[pos]
        pos += 1
        value += (b & 127) << shift
        shift += 7
        if b < 128:
            if value > 0xFFFFFFFF:
                raise HpackError("integer too large")
            return value, pos
    raise HpackError("integer too long")


def encode_string(data, huffman):
    if huffman:
        h = huffman_encode(data)
        return encode_int(len(h), 7, 0x80) + h
    return encode_int(len(data), 7, 0) + data


def decode_string(buf, pos):
    if pos >= len(buf):
        raise HpackError("truncated string")
    huff = buf[pos] >= 128
    n, pos = decode_int(buf, pos, 7)
    if n > len(buf) - pos:
        raise HpackError("string overruns block")
    raw = bytes(buf[pos:pos + n])
    pos += n
    return (huffman_decode(raw) if huff else raw), pos


class Table:
    """The dynamic table: newest entry first."""

    def __init__(self, max_size=4096, limit=4096):
        self.entries = []
        self.max_size = max_size
        self.limit = limit

    @property
    def size(self):
        return sum(len(n) + len(v) + 32 for n, v in self.entries)

    def evict(self):
        while self.entries and self.size > self.max_size:
            self.entries.pop()

    def resize(self, new_max):
        if new_max > self.limit:
            raise HpackError("size update above limit")
        self.max_size = new_max
        self.evict()

    def add(self, name, value):
        need = len(name) + len(value) + 32
        if need > self.max_size:
            self.entries = []
            return
        while self.entries and self.size + need > self.max_size:
            self.entries.pop()
        self.entries.insert(0, (name, value))

    def get(self, index):
        if index == 0:
            raise HpackError("index 0")
        if index <= len(STATIC_TABLE):
            return STATIC_TABLE[index - 1]
        d = index - len(STATIC_TABLE) - 1
        if d >= len(self.entries):
            raise HpackError("index out of range")
        return self.entries[d]


class Decoder:
    def __init__(self, limit=4096, max_list=16384):
        self.table = Table(limit, limit)
        self.max_list = max_list

    def decode(self, block):
        fields = []
        pos = 0
        seen_field = False
        list_size = 0
        while pos < len(block):
            b = block[pos]
            if b >= 128:
                idx, pos = decode_int(block, pos, 7)
                name, value = self.table.get(idx)
            elif b >= 64 or b < 32:
                prefix = 6 if b >= 64 else 4
                idx, pos = decode_int(block, pos, prefix)
                if idx == 0:
                    name, pos = decode_string(block, pos)
                else:
                    name = self.table.get(idx)[0]
                value, pos = decode_string(block, pos)
                if b >= 64:
                    self.table.add(name, value)
            else:
                if seen_field:
                    raise HpackError("size update after a field")
                size, pos = decode_int(block, pos, 5)
                self.table.resize(size)
                continue
            seen_field = True
            list_size += len(name) + len(value) + 32
            if list_size > self.max_list:
                raise HpackError("header list too large")
            fields.append((name, value))
        return fields


class Encoder:
    """A full encoder: indexing, Huffman, size updates. Used to make test input."""

    def __init__(self, max_size=4096, rng=None):
        self.table = Table(max_size, max_size)
        self.rng = rng

    def size_update(self, new_max):
        self.table.resize(new_max)
        return encode_int(new_max, 5, 0x20)

    def find(self, name, value):
        full = None
        named = None
        for i, (n, v) in enumerate(STATIC_TABLE):
            if n == name:
                if v == value and full is None:
                    full = i + 1
                if named is None:
                    named = i + 1
        for i, (n, v) in enumerate(self.table.entries):
            if n == name:
                if v == value and full is None:
                    full = len(STATIC_TABLE) + 1 + i
                if named is None:
                    named = len(STATIC_TABLE) + 1 + i
        return full, named

    def encode(self, fields, choose):
        """`choose(kind_options)` picks a representation, for randomized coverage."""
        out = bytearray()
        for name, value in fields:
            full, named = self.find(name, value)
            kind = choose(full is not None)
            huff_name = choose(None) if self.rng is None else self.rng.random() < 0.5
            huff_value = choose(None) if self.rng is None else self.rng.random() < 0.5
            if kind == "indexed" and full is not None:
                out += encode_int(full, 7, 0x80)
                continue
            mode = {"incremental": (6, 0x40), "without": (4, 0x00), "never": (4, 0x10)}.get(
                kind, (4, 0x00))
            use_name = named is not None and (self.rng is None or self.rng.random() < 0.7)
            if use_name:
                out += encode_int(named, mode[0], mode[1])
            else:
                out += encode_int(0, mode[0], mode[1]) + encode_string(name, huff_name)
            out += encode_string(value, huff_value)
            if kind == "incremental":
                self.table.add(name, value)
        return bytes(out)


def check_table():
    total = sum(Fraction(1, 1 << n) for n in HUFFMAN_LENGTHS)
    assert total == 1, total
    assert huffman_encode(b"www.example.com") == bytes.fromhex("f1e3c2e5f23a6ba0ab90f4ff")
    assert huffman_decode(bytes.fromhex("a8eb10649cbf")) == b"no-cache"
    assert huffman_decode(bytes.fromhex("25a849e95ba97d7f")) == b"custom-key"
    return True


# ---------------------------------------------------------------------------------------
# Frames (RFC 9113 §4.1)

def frame(kind, flags, stream, payload):
    n = len(payload)
    return bytes([n >> 16, (n >> 8) & 255, n & 255, kind, flags]) + (stream & 0x7FFFFFFF).to_bytes(
        4, "big") + payload


def read_frames(data):
    """Split a byte string into (length, type, flags, stream, payload) tuples and a rest."""
    out = []
    pos = 0
    while len(data) - pos >= 9:
        n = int.from_bytes(data[pos:pos + 3], "big")
        if len(data) - pos - 9 < n:
            break
        kind = data[pos + 3]
        flags = data[pos + 4]
        stream = int.from_bytes(data[pos + 5:pos + 9], "big") & 0x7FFFFFFF
        out.append((n, kind, flags, stream, bytes(data[pos + 9:pos + 9 + n])))
        pos += 9 + n
    return out, bytes(data[pos:])


if __name__ == "__main__":
    print("table", check_table())
