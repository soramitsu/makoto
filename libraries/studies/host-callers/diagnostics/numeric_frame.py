"""Compare the linked numeric parser against independently framed Python integers."""
import argparse
from pathlib import Path
from random import Random
import struct

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory
from writers.compare import SCHEMA, crc64, minimal

SCHEMAS = (SCHEMA, bytes.fromhex("ba2ffed52e4d8ee16f17efefe1828524"),
           bytes.fromhex("e4769984c81ce0e8b678f2eb06274ee3"))


def frame(kind, raw, scale, count=None):
    body = struct.pack("<I", len(raw) if count is None else count) + raw
    if kind:
        body += bytes([scale])
    return b"NRT0\0\0" + SCHEMAS[kind] + struct.pack("<BQQB", 0, len(body), crc64(body), 0) + body


def vectors():
    # At each width exercise a positive sign pad and the most negative
    # representable signed value. A Quantity never accepts a negative integer.
    for width in range(1, 65):
        positive = 127 if width == 1 else 1 << (8 * width - 9)
        negative = -(1 << (8 * width - 1))
        for value, kind in ((positive, width % 3), (negative, (width + 1) % 3)):
            raw = minimal(value)
            scale = 28 if kind else 0
            require(len(raw) == width, f"Bad reference width {width}")
            yield kind, frame(kind, raw, scale), (kind != 2 or value >= 0) and (not scale or value % 10 != 0)
    for kind in range(3):
        for value in (0, -10, 10, -1, 1):
            raw = minimal(value)
            for scale in ((0, 1, 28, 29) if kind else (0,)):
                valid = (kind != 2 or value >= 0) and scale <= 28 and (not scale or value % 10 != 0)
                yield kind, frame(kind, raw, scale), valid
        # These invalid fields have correct Norito metadata and CRC.
        for raw in (b"\0", b"\x7f\0", b"\x80\xff", b"\x01" * 65):
            yield kind, frame(kind, raw, 0), False
        yield kind, frame(kind, b"\x01", 0, count=2), False
        original = frame(kind, b"\x01", 0)
        yield (kind + 1) % 3, original, False
        yield kind, original[:-1], False
        yield kind, original + b"\x00", False
        for index in (0, 6, 23, 31, 39, 44):
            changed = bytearray(original)
            changed[index] ^= 1
            yield kind, bytes(changed), False


def cases():
    for i, (kind, wire, expected) in enumerate(vectors()):
        for start in (0, i % 63 + 1):
            data = b"\xa5" * start + wire + b"\x55\xaa"
            yield f"{kind} {start} {start + len(wire)} {data.hex()} {int(expected)}\n"

    # All three schemas at both signed extrema and two interior values,
    # with and without unrelated bytes preceding the selected frame.
    rng = Random(97860845)
    for width in range(1, 65):
        limit = 1 << (8 * width - 1)
        least = (limit >> 8) or 1
        for value in (limit - 1, -limit, rng.randrange(least, limit), rng.randrange(-limit, -least)):
            raw = minimal(value)
            require(len(raw) == width, f"Bad reference width {width}")
            for kind in range(3):
                for scale in ((0, 28) if kind else (0,)):
                    wire = frame(kind, raw, scale)
                    expected = (kind != 2 or value >= 0) and (not scale or value % 10 != 0)
                    for start in (0, rng.randint(1, 97)):
                        data = rng.randbytes(start) + wire + rng.randbytes(rng.randrange(65))
                        yield f"{kind} {start} {start + len(wire)} {data.hex()} {int(expected)}\n"

    # Flip each byte in a unit frame without recomputing its checksum.
    for kind in range(3):
        wire = frame(kind, b"\x01", 0)
        for start in (0, 7):
            data = rng.randbytes(start) + wire
            for index in range(start, len(data)):
                changed = bytearray(data)
                changed[index] ^= 128
                yield f"{kind} {start} {len(data)} {changed.hex()} 0\n"
            maximum = (1 << 64) - 1
            for lo, hi in ((len(data), start), (0, maximum), (start, len(data) + 1), (maximum, maximum)):
                yield f"{kind} {lo} {hi} {data.hex()} 0\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with numeric_frame.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha_config", "iroha", "iroha_p2p"), "Expected a linked host trial")
    print(f"Source tree {tree}", flush=True)
    data = "".join(cases()).encode()
    require(data.count(b"\n") == 3288, "Review the numeric frame comparison inventory")
    run_comparisons("numeric_frame", args.driver, source / name, tree, data,
                    {"numeric_frame::valid": 3288})


if __name__ == "__main__":
    main()
