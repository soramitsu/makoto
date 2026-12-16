"""Compare the current and prior wire writers to independent encoders."""
import argparse
from collections import Counter
import ctypes as ct
import json
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

U8 = ct.c_uint8
U64 = ct.c_uint64
SENTINEL = bytes(((i * 91 + 17) % 255 + 1) for i in range(96))
MASK = 2**64 - 1
SCHEMA = bytes.fromhex("07c039457363b9e1d36bbd31d93dec4a")


def crc64(data):
    """Bitwise CRC-64/XZ, independent of the Norito nibble table."""
    crc = MASK
    for b in data:
        crc ^= b
        for _ in range(8):
            crc = (crc >> 1) ^ (0xc96c5795d7870f42 if crc & 1 else 0)
    return crc ^ MASK


def minimal(n):
    if not n:
        return b""
    bits = (n if n >= 0 else ~n).bit_length()
    return n.to_bytes(1 + bits // 8, "little", signed=True)


def integer(n):
    raw = minimal(n)
    body = struct.pack("<I", len(raw)) + raw
    return b"NRT0\0\0" + SCHEMA + struct.pack("<BQQB", 0, len(body), crc64(body), 0) + body


def bare(n, scale):
    if n >= 2**511 or scale > 28 or (scale and n % 10 == 0):
        return None
    raw = minimal(n)
    return struct.pack("<BI", len(raw) + 4, len(raw)) + raw + struct.pack("<BI", 4, scale)


class IntWord(ct.Structure):
    _fields_ = [("magnitude", U8 * 8), ("negative", U8), ("zero", U8), ("limbs", U64)]


class Quantity(ct.Structure):
    _fields_ = [("magnitude", U8 * 64), ("scale", ct.c_uint32)]


class Buffer(ct.Structure):
    _fields_ = [("data", ct.POINTER(U8)), ("length", U64)]


class Result(ct.Structure):
    _fields_ = [("tag", U8), ("value", U64)]


def api(lib, name, result, *args):
    function = getattr(lib, "makoto_4wire_" + name)
    function.argtypes = args
    function.restype = result
    return function


def check(label, status, out, expected, counts):
    accepted = expected is not None
    wanted = bytearray(SENTINEL)
    if accepted:
        wanted[8:8 + len(expected)] = expected
    if status.tag != accepted or (accepted and status.value != len(expected)):
        raise ValueError(f"{label} expected length {len(expected) if accepted else None}, "
                         f"got tag {status.tag} and length {status.value}")
    if bytes(out) != wanted:
        offset = next(i for i, b in enumerate(out) if b != wanted[i])
        raise ValueError(f"{label} at output index {offset-8}, expected {wanted[offset]}, got {out[offset]}")
    counts["success" if accepted else "rejected"] += 1


def integers(lib, rng):
    convert = api(lib, "13numeric_frame_int_word", IntWord, U64, U8)
    length = api(lib, "13numeric_frame_int_word_frame_len", U64, ct.POINTER(IntWord))
    writers = {key: api(lib, f"13numeric_frame_{key}write_int_word", Result,
                        ct.POINTER(IntWord), ct.POINTER(Buffer)) for key in ("", "prior_")}
    values = {0, 1, MASK}
    for bit in range(7, 64, 8):
        for change in (-1, 0, 1):
            values.update(((sign * (1 << bit) + change) & MASK for sign in (-1, 1)))
    values.update(rng.getrandbits(64) for _ in range(512))
    counts = Counter()
    for raw in sorted(values):
        for signed in (False, True):
            n = raw - 2**64 if signed and raw >= 2**63 else raw
            frame = integer(n)
            word = convert(raw, signed)
            if (bytes(word.magnitude) != abs(n).to_bytes(8, "little") or word.negative != (n < 0)
                    or word.zero != (n == 0) or word.limbs != 1 + (abs(n) >= 2**63)
                    or length(ct.byref(word)) != len(frame)):
                raise ValueError(f"incorrect int_word or frame length for {n}")
            for cap in sorted({0, 39, 40, 43, 44, len(frame)-1, len(frame), len(frame)+1, 64}):
                for key, write in writers.items():
                    out = (U8 * len(SENTINEL)).from_buffer_copy(SENTINEL)
                    buf = Buffer(ct.cast(ct.byref(out, 8), ct.POINTER(U8)), cap)
                    status = write(ct.byref(word), ct.byref(buf))
                    check(f"{key}int_word({raw}, {signed}, {cap})", status, out,
                          frame if len(frame) <= cap else None, counts)
    return counts


def quantities(lib, rng):
    writers = {key: api(lib, f"8quantity_{key}write_bare", Result, Quantity,
                        ct.POINTER(U8 * 75)) for key in ("", "prior_")}
    values = {0, 1, 10, 100, 2**511 - 1, 2**511, 2**512 - 1}
    for bit in range(7, 512, 8):
        values.update(2**bit + change for change in (-1, 0, 1))
    cases = {(n, scale) for n in values for scale in (0, 1, 28, 29, 2**32 - 1)}
    cases.update((rng.getrandbits(rng.randrange(513)), rng.randrange(30)) for _ in range(1024))
    counts = Counter()
    for n, scale in sorted(cases):
        q = Quantity((U8 * 64).from_buffer_copy(n.to_bytes(64, "little")), scale)
        expected = bare(n, scale)
        for key, write in writers.items():
            out = (U8 * len(SENTINEL)).from_buffer_copy(SENTINEL)
            status = write(q, ct.byref((U8 * 75).from_buffer(out, 8)))
            check(f"{key}write_bare({n}, {scale})", status, out, expected, counts)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    if crc64(b"123456789") != 0x995dc9bbdf1939fa:
        raise ValueError("CRC64-XZ self-test failed")
    rng = random.Random(0x1A3E)
    module = json.loads(args.module.read_bytes())
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        (tmp / "writer.c").write_text(module["source"])
        mode = "-dynamiclib" if sys.platform == "darwin" else "-shared"
        subprocess.run([args.cc, "-std=c11", "-O2", "-fPIC", mode, "writer.c", "-o", "writer.so"],
                       cwd=tmp, check=True)
        lib = ct.CDLL(str(tmp / "writer.so"))
        counts = {"both_integer_writers": integers(lib, rng),
                  "both_quantity_writers": quantities(lib, rng)}
        if counts != {"both_integer_writers": {"rejected": 13418, "success": 6720},
                      "both_quantity_writers": {"rejected": 1106, "success": 2912}}:
            raise ValueError(f"Changed writer case inventory {counts}")
        print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
