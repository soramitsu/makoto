"""Derive the compact resource response from nested fields and recover its unique spans."""
from collections import defaultdict
from dataclasses import dataclass
from hashlib import sha256
from struct import pack

from .stream_blake2 import _array


_RESPONSE = b"iroha.torii.v1.ledger.resource-names.response"
_WORLD = b"iroha.sumeragi.world-state-snapshot.v1"
_NO_FIELD = (1 << 64) - 1
_CAPACITY = 512


def _schema(name):
    return sha256(b"norito:v1:type-name\0" + name).digest()[:16]


def _crc64(data):
    """CRC-64/XZ with the reflected ECMA polynomial."""
    crc = (1 << 64) - 1
    for byte in data:
        crc ^= byte
        for _ in range(8):
            crc = (crc >> 1) ^ (0xc96c5795d7870f42 if crc & 1 else 0)
    return crc ^ ((1 << 64) - 1)


def _frame(name, payload):
    return b"NRT0\0\0" + _schema(name) + pack("<BQQB", 0, len(payload), _crc64(payload), 2) + payload


def _field(data):
    size = len(data)
    prefix = bytearray()
    while size >= 128:
        prefix.append(128 | (size & 127))
        size >>= 7
    prefix.append(size)
    return bytes(prefix) + data


@dataclass(frozen=True)
class _Counted:
    data: bytes


def _writer(prefix, parent):
    if len(prefix) > _CAPACITY:
        raise ValueError("Fixture exceeds the encoder buffer")
    started = "true" if len(prefix) > 40 else "false"
    buffer = _array(prefix.ljust(_CAPACITY, b"\0"))
    return f"(#1,8,{len(prefix)},false,{started},{parent}),{buffer}"


def _render(cases, children, prefix=bytes(40), parent=_NO_FIELD):
    """Render a tuple as a record. An open field reserves one byte until its size is known."""
    for child in children:
        before = _writer(prefix, parent)
        if isinstance(child, tuple):
            start = len(prefix)
            marker = f"({start},{parent})"
            opened = prefix + b"\0"
            cases["encoder::begin_field"].add(f"({before}) => ({marker},{_writer(opened, start)})")
            content = _render(cases, child, opened, start)
            before = _writer(content, start)
            op, arg = "finish_field", marker
            prefix += _field(content[start + 1:])
        elif isinstance(child, _Counted):
            op, arg = "write_bytes", _array(child.data)
            prefix += pack("<Q", len(child.data)) + child.data
        elif isinstance(child, int):
            op, arg = "write_nonzero", f"8,{child}"
            prefix += pack("<Q", child)
        else:
            op, arg = "write_field", _array(child)
            prefix += _field(child)
        cases[f"encoder::{op}"].add(f"({before},{arg}) => ((),{_writer(prefix, parent)})")
    return prefix


def _span(packet, data):
    start = packet.index(data)
    if packet.find(data, start + 1) != -1:
        raise ValueError("Ambiguous resource payload")
    return start, start + len(data)


def _join(first, tail, join, used):
    if join > len(first) or used > min(1 << 27, join + len(tail)):
        return None
    return (first[:join] + tail)[:used]


def equations() -> dict[str, set[str]]:
    network, challenge = bytes([5]) * 32, bytes([7]) * 32
    height, block, world, keys = 2, bytes([1]) * 48, b"World", b"Keys"
    header = ((height,),) + (b"",) * 11
    tip = (header, (_Counted(block),), b"")
    body = (challenge, b"", network) + (b"",) * 7 + (tip,)
    fields = ((body, b""), world, b"", keys, b"")

    cases = defaultdict(set)
    cases["encoder::start"].add(f"(#1,8) => ((#1,8,40,false,false,{_NO_FIELD}))")
    raw = _render(cases, fields)
    packet = _frame(_RESPONSE, raw[40:])
    size = len(packet)
    buffer = packet.ljust(_CAPACITY, b"\0")
    data = _array(buffer)
    cases["encoder::seal"].add(
        f"({_writer(raw, _NO_FIELD)},{_array(_schema(_RESPONSE))}) => (Some({size}),{data})"
    )

    # Read offsets directly from the unique byte strings, independent of the field parser.
    start, end = _span(packet, block)
    left, right = _span(packet, world)
    key_start, key_end = _span(packet, keys)
    key_span = f"({key_start},{key_end})"
    cut = f"Some((({start},{end}),({left},{right}),{key_span}))"
    expected = (size, network, challenge, height)
    for args in (expected, (size - 1, network, challenge, height), (size, network, challenge, height + 1),
                 (size, network, network, height), (size, challenge, challenge, height)):
        used, chain, nonce, at = args
        result = cut if args == expected else "None"
        cases["resource_names::open"].add(f"({data},{used},{_array(chain)},{_array(nonce)},{at}) => ({result})")
    cases["resource_names::copy_range"].add(
        f"({data},[],{_CAPACITY},{key_span},{_array(bytes(len(keys)))},0) => (true,{_array(keys)})"
    )
    framed = _frame(_WORLD, world)
    world_args = f"({left},{right}),{_array(bytes(len(framed)))}"
    result = f"(Some({len(framed)}),{_array(framed)})"
    cases["resource_names::frame_world"].add(f"({data},{world_args}) => {result}")

    # The same scratch buffer survives every split, including unused bytes from older tails.
    tail = bytearray(_CAPACITY)
    params = f"{_array(network)},{_array(challenge)},{height}"
    joins = (0, 1, 23, 39, 40, 41, start - 1, start, end - 1, left - 1, left + 1, right, size - 1, size)
    for join in joins:
        tail[:size - join] = packet[join:]
        if _join(buffer, tail, join, size) != packet:
            raise ValueError("Incorrect split")
        sources = f"{data},{_array(tail)},{join}"
        cases["resource_names::open_split"].add(f"({sources},{size},{params}) => ({cut})")
        cases["resource_names::frame_world_split"].add(f"({sources},{world_args}) => {result}")
    for join, used in ((size, (1 << 27) + 1), (size + 1, size + _CAPACITY + 2)):
        if _join(buffer, tail, join, used) is not None:
            raise ValueError("Expected a refused split")
        cases["resource_names::open_split"].add(f"({data},{_array(tail)},{join},{used},{params}) => (None)")
    return cases
