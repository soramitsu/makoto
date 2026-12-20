"""Independent reference for the strict CBOR subset of the Makoto `ciborium` library.

Standard library only. Written from RFC 8949 and from the accept rules of
niue-core/operator-gateway/src/webauthn.rs (`decode_item`), not from the Makoto source.

A value is a tuple:
    ("u", n)         unsigned integer n
    ("n", n)         negative integer -1 - n
    ("b", bytes)     byte string
    ("t", bytes)     text string (valid UTF-8)
    ("a", (v, ...))  array
    ("m", ((k, v), ...))  map, in encoded order
    ("s", 20|21|22)  false, true, null

`dump` renders a value in the line format the Makoto harness prints.
"""


class Refused(Exception):
    pass


def _argument(data, pos, end, info, canonical):
    """Return (argument, next position) for additional information `info`."""
    if info < 24:
        return info, pos
    if info >= 28:
        raise Refused("indefinite" if info == 31 else "reserved")
    width = 1 << (info - 24)
    if pos + width > end:
        raise Refused("truncated")
    value = int.from_bytes(data[pos:pos + width], "big")
    if canonical:
        smallest = {1: 24, 2: 1 << 8, 4: 1 << 16, 8: 1 << 32}[width]
        if value < smallest:
            raise Refused("non-canonical")
    return value, pos + width


def _decode(data, pos, end, depth, limits):
    max_depth, max_items, canonical = limits
    if depth > max_depth:
        raise Refused("depth")
    if pos >= end:
        raise Refused("truncated")
    initial = data[pos]
    major, info = initial >> 5, initial & 0x1F
    arg, pos = _argument(data, pos + 1, end, info, canonical)
    if major == 0:
        return ("u", arg), pos
    if major == 1:
        return ("n", arg), pos
    if major in (2, 3):
        if arg > end - pos:
            raise Refused("truncated")
        raw = bytes(data[pos:pos + arg])
        if major == 3:
            try:
                raw.decode("utf-8", errors="strict")
            except UnicodeDecodeError:
                raise Refused("utf8")
        return ("b" if major == 2 else "t", raw), pos + arg
    if major == 4:
        if arg > max_items:
            raise Refused("items")
        items = []
        for _ in range(arg):
            value, pos = _decode(data, pos, end, depth + 1, limits)
            items.append(value)
        return ("a", tuple(items)), pos
    if major == 5:
        if arg > max_items:
            raise Refused("items")
        entries = []
        for _ in range(arg):
            key, pos = _decode(data, pos, end, depth + 1, limits)
            value, pos = _decode(data, pos, end, depth + 1, limits)
            entries.append((key, value))
        return ("m", tuple(entries)), pos
    if major == 7 and info in (20, 21, 22):
        return ("s", info), pos
    raise Refused("unsupported")


def _has_duplicate(value):
    """Some map in `value` has two keys of equal value."""
    kind = value[0]
    if kind == "a":
        return any(_has_duplicate(v) for v in value[1])
    if kind == "m":
        keys = [k for k, _ in value[1]]
        if any(keys[i] == keys[j] for i in range(len(keys)) for j in range(i)):
            return True
        return any(_has_duplicate(k) or _has_duplicate(v) for k, v in value[1])
    return False


def decode(data, max_depth=8, max_items=64, canonical=False, exact=True):
    """Return ("ok", value, end) or ("err", reason).

    Well-formedness and the bounds are checked first over the whole item; duplicate map
    keys are reported only for an otherwise valid item, then trailing bytes."""
    if max_depth > 64 or max_items > 1 << 32:
        return ("err", "limits")
    try:
        value, end = _decode(data, 0, len(data), 0, (max_depth, max_items, canonical))
    except Refused as refusal:
        return ("err", str(refusal))
    if _has_duplicate(value):
        return ("err", "duplicate")
    if exact and end != len(data):
        return ("err", "trailing")
    return ("ok", value, end)


def dump(value):
    kind = value[0]
    if kind == "u":
        return "u%d" % value[1]
    if kind == "n":
        return "n%d" % value[1]
    if kind in ("b", "t"):
        return kind + value[1].hex()
    if kind == "a":
        return "[" + ",".join(dump(v) for v in value[1]) + "]"
    if kind == "m":
        return "{" + ",".join(dump(k) + ":" + dump(v) for k, v in value[1]) + "}"
    return {20: "F", 21: "T", 22: "N"}[value[1]]


def line(result):
    if result[0] == "ok":
        return "ok %d %s" % (result[2], dump(result[1]))
    return "err"


# Encoder for the same subset (shortest form), used to build corpus entries.
def head(major, arg):
    if arg < 24:
        return bytes([(major << 5) | arg])
    for info, width in ((24, 1), (25, 2), (26, 4), (27, 8)):
        if arg < (1 << (8 * width)):
            return bytes([(major << 5) | info]) + arg.to_bytes(width, "big")
    raise ValueError("argument too large")


def encode(value):
    kind = value[0]
    if kind == "u":
        return head(0, value[1])
    if kind == "n":
        return head(1, value[1])
    if kind == "b":
        return head(2, len(value[1])) + value[1]
    if kind == "t":
        return head(3, len(value[1])) + value[1]
    if kind == "a":
        return head(4, len(value[1])) + b"".join(encode(v) for v in value[1])
    if kind == "m":
        return head(5, len(value[1])) + b"".join(encode(k) + encode(v) for k, v in value[1])
    return bytes([0xE0 | value[1]])
