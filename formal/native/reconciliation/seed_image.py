#!/usr/bin/env python3
"""Check the pinned Rust retail generator in the Apple ARM64 image.

All addresses are unslid. The instruction matcher covers the path from
a successful receipt allocation to the existing column setup, including
the zero-divisor edge. The archive is read as data. The bit controls
target the instruction and constant checks independently of the file pins.
"""
import argparse
from copy import copy
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import struct

if __package__:
    from . import capture_code as capture
else:
    import capture_code as capture

require = capture.require
START = 0x1000037a0
END = capture.SETUP
TABLE = 0x10004a6d0
SEED = 0x0123456789abcdef
FACTOR = 0x2545f4914f6cdd1d
MONTH = 1_793_530_800_000
MASK = (1 << 64) - 1


def _mov(dst, src):
    return 0xaa0003e0 | src << 16 | dst


def _mul(dst, a, b, *, high=False):
    return (0x9bc07c00 if high else 0x9b007c00) | b << 16 | a << 5 | dst


def _cmp(a, b):
    return 0xeb00001f | b << 16 | a << 5


def _sub(dst, a, b):
    return 0xcb000000 | b << 16 | a << 5 | dst


def _scaled(dst, src, shift):
    """ADD Xd, Xn, Xn, LSL #shift."""
    return 0x8b000000 | src << 16 | shift << 10 | src << 5 | dst


class _Reader(capture._Reader):
    def __init__(self, words):
        super().__init__(START, words)
        self.branches = []
        self.draws = []
        self.loads = []

    def branch(self, kind, target):
        opcode = {"b": 0x14000000, "eq": 0x54000000, "hi": 0x54000008, "cbz_x6": 0xb4000006}
        self.branches.append([START + 4 * self.i, kind, target])
        self.jump(target, opcode[kind])

    def constant(self, reg, value, *, bits=64):
        """MOVZ with ascending MOVK updates, including the destination width."""
        require(0 <= value < 1 << bits, "generator constant out of range")
        size = 1 << 31 if bits == 64 else 0
        self.need(size | 0x52800000 | (value & 65535) << 5 | reg)
        for part in range(1, (value.bit_length() + 15) // 16):
            self.need(size | 0x72800000 | part << 21 | (value >> (part * 16) & 65535) << 5 | reg)

    def pattern(self, reg, width, expected, *, patch=None):
        """Decode the ORR-from-XZR masks of period 2 or 4 and optional MOVK.

        Require the canonical rotation field even for encodings with identical
        architectural effects. Every repeated element has half its bits set.
        """
        word = self.word()
        rot = word >> 16 & 63
        length = (64 - 2 * width) | (width // 2 - 1)
        require(rot < width and word == 0xb20003e0 | rot << 16 | length << 10 | reg,
                "changed logical immediate")
        base = (1 << (width // 2)) - 1
        repeated = base * (MASK // ((1 << width) - 1))
        mask = (repeated >> rot | repeated << (64 - rot)) & MASK
        if patch is not None:
            shift = 16 * patch
            value = expected >> shift & 65535
            self.need(0xf2800000 | patch << 21 | value << 5 | reg)
            mask = (mask & ~(65535 << shift)) | value << shift
        require(mask == expected, "wrong arithmetic threshold or reciprocal")

    def vector(self, reg, base, address):
        self.loads.append([START + 4 * self.i, reg, address])
        self.page(base, address)
        self.need(capture._memory(reg, base, address & 4095, size=16))

    def draw(self, dst):
        self.draws.append([START + 4 * self.i, dst])
        # X3 is the evolving state. Only the returned Xd is multiplied.
        for right, amount in ((True, 12), (False, 25), (True, 27)):
            self.need(0xca000000 | right << 22 | 3 << 16 | amount << 10 | 3 << 5 | 3)
        self.need(_mul(dst, 3, 9))

    def remainder(self, dst, tmp, reciprocal, shift):
        # Subtract the quotient times 1 + 2^shift from the original draw.
        self.need(_mul(tmp, dst, reciprocal, high=True),
                  0xd340fc00 | shift << 16 | tmp << 5 | tmp,
                  _scaled(tmp, tmp, shift), _sub(dst, dst, tmp))


def _constants(r):
    r.need(_mov(22, 0), capture._memory(19, 31, 80, load=False))
    r.constant(9, FACTOR)
    r.constant(8, capture.ROWS, bits=32)
    r.need(capture._add(10, 0, 122))
    r.constant(3, SEED)
    r.pattern(11, 4, (4 * (1 << 64) + 1) // 5, patch=0)
    r.pattern(12, 4, MASK // 5)
    r.vector(0, 13, TABLE + 16)
    r.vector(1, 13, TABLE + 32)
    r.constant(13, 1000, bits=32)
    r.need(capture._add(14, 31, 1008))
    r.pattern(15, 4, MASK // 10, patch=3)
    r.constant(16, MONTH + 1)
    r.constant(17, 1, bits=32)
    r.vector(2, 0, TABLE)
    r.pattern(0, 2, (2 * (1 << 64) + 1) // 3, patch=0)
    r.pattern(1, 2, MASK // 3)
    r.need(0x4f00e400 | 9 << 5 | 3)  # MOVI.16B v3, #9
    r.constant(2, capture.ROWS, bits=32)
    r.branch("b", 0x100003908)


def _payment(r):
    r.constant(4, 0)
    r.constant(20, 0)
    r.draw(5)
    r.remainder(5, 6, 0, 1)
    r.need(capture._add(5, 5, 1))
    r.draw(6)
    r.need(_scaled(7, 5, 2), 0xd37ff8e7,  # double 5*n
           _mul(6, 6, 0), _cmp(6, 1), 0x9a8793e7)  # CSEL x7, xzr, x7, LS
    r.constant(19, 1, bits=32)
    r.need(capture._add(21, 31, 368), capture._pair(3, 3, 31, 1008, vector=True),
           capture._memory(19, 31, 688, load=False), capture._add(23, 31, 880),
           _mov(6, 7), _mov(25, 5), _mov(24, 7))


def _commit(r):
    # The alternative arms have selected different destinations in X23
    # and X21. Some of the reloaded slots supply unused option payloads.
    r.need(capture._memory(25, 23, 0, load=False), capture._memory(24, 21, 0, load=False))
    for reg, pos in [(21, 176), (23, 688), (24, 880), (25, 368)]:
        r.need(capture._memory(reg, 31, pos))

    sites = []
    offset = 0
    for reg, width in [(20, 8), (21, 8), (23, 8), (2, 16), (17, 8), (24, 8), (25, 8),
                       (2, 16), (17, 8), (6, 8), (7, 8), (4, 8), (5, 8), (19, 1), (19, 1)]:
        op = {1: 0x38000000, 8: 0xf8000000, 16: 0x3c800000}[width]
        r.need(op | ((offset - 122) & 511) << 12 | 10 << 5 | reg)
        sites.append([offset, width])
        offset += width
    require(offset == 122, "wrong hash destination")
    r.need(capture._pair(4, 5, 31, 1008, vector=True, load=True),
           0xac800000 | (160 // 16) << 15 | 5 << 10 | 10 << 5 | 4,
           0xf1000000 | 1 << 10 | 2 << 5 | 2)
    r.branch("eq", END)
    return sites + [[offset, 32]]


def _kind_and_maintenance(r):
    r.draw(4)
    r.need(_mul(4, 4, 11), _cmp(4, 12))
    r.branch("hi", 0x100003834)
    r.need(capture._pair(0, 1, 31, 1008, vector=True), capture._memory(13, 31, 1040, load=False))
    r.draw(4)
    r.remainder(4, 5, 11, 2)
    r.need(0xf8607800 | 4 << 16 | 14 << 5 | 6)  # LDR x6,[x14,x4,LSL #3]
    r.draw(4)
    r.need(_mul(4, 4, 11), 0x93c40484, _mov(7, 6), _cmp(4, 15))  # ROR x4,x4,#1
    r.branch("hi", 0x100003990)
    r.branch("cbz_x6", 0x10000493c)
    r.draw(4)
    r.need(0x9ac00800 | 6 << 16 | 4 << 5 | 5,  # UDIV x5,x4,x6
           0x9b008000 | 6 << 16 | 4 << 10 | 5 << 5 | 7)  # MSUB x7,x5,x6,x4
    r.constant(5, 0)
    r.constant(19, 0, bits=32)
    r.constant(24, 0)
    r.need(_sub(4, 6, 7), capture._add(21, 31, 688), capture._add(23, 31, 176))
    r.constant(20, 1, bits=32)
    r.need(_mov(25, 16))
    r.branch("b", 0x1000038a4)


def decode(words):
    """Require complete coverage of all blocks, including the fourth draw."""
    r = _Reader(words)
    _constants(r)
    _payment(r)
    stores = _commit(r)
    _kind_and_maintenance(r)
    r.done()
    return {"branches": r.branches, "draws": r.draws, "vector_loads": r.loads, "stores": stores}


def _table(image):
    section = image._section("__TEXT", "__const")
    require(section.backed and section.addr <= TABLE and TABLE + 48 <= section.addr + section.size,
            "generator vectors outside immutable constants")
    require(not any(TABLE - 8 < p < TABLE + 48 for p in image.patches), "fixup in generator vectors")
    return list(struct.unpack("<6Q", image.read(TABLE, 48)))


def constants(table):
    require(table == [7, MONTH, 100, 200, 300, 500], "wrong generator vectors")


def check(run: Path) -> dict:
    previous = capture.check(run)
    image = capture.driver.arm.Image(run / "measure")
    require(sha256(image.data).hexdigest() == previous["files"]["measure"], "changed generator image")
    main, body = capture._code(image, "_4main4main")
    require(main == previous["main"]["start"] and START < END and
            main <= START < END <= main + len(body) * 4, "unmapped generator")
    lo, hi = (START - main) // 4, (END - main) // 4
    words = body[lo:hi]
    require(len(words) == 133 and body[hi:hi + 28] == previous["main"]["setup"], "wrong generator exit")
    require(body[lo - 1] == 0xb4009160, "missing allocator failure edge")
    fields = decode(words)
    require(fields["stores"] == previous["receipts"]["stores"], "different receipt writes")
    table = _table(image)
    constants(table)
    # The same mutation engine checks 32-bit instruction words and the
    # twelve 32-bit halves of the three 128-bit vectors.
    halves = list(struct.unpack("<12I", struct.pack("<6Q", *table)))

    def check_halves(items):
        constants(list(struct.unpack("<6Q", struct.pack("<12I", *items))))

    return {"start": START, "end": END, "table_address": TABLE, "table": table, "words": words,
            "image_sha256": previous["files"]["measure"], "seed": SEED, "multiplier": FACTOR,
            "rejected_bits": capture._changes(words, decode),
            "rejected_data_bits": capture._changes(halves, check_halves), **fields}


def controls(run: Path) -> list[str]:
    """Check structural changes and wrong operands on private copies."""
    record = check(run)
    words, table = record["words"], record["table"]
    rejected = []

    def reject(label, read, value, reason):
        try:
            read(value)
        except ValueError as exc:
            require(reason in str(exc), f"{label} failed for a different reason: {exc}")
            rejected.append(label)
        else:
            raise ValueError("accepted " + label)

    reject("truncated loop", decode, words[:-1], "truncated instruction stream")
    reject("extra loop word", decode, words + [words[0]], "trailing instructions")
    reject("short table", constants, table[:-1], "wrong generator vectors")
    reject("swapped tariffs", constants, table[:2] + table[4:] + table[2:4], "wrong generator vectors")
    # A noncanonical immr encodes the same rotation modulo four.
    for label, index, word, reason in (
        ("equivalent mask alias", 13, words[13] | 4 << 16, "changed logical immediate"),
        ("seed high halfword", 12, words[5] & ~31 | 3, "wrong instruction"),
        ("wrong constant page", 16, words[16] + 32, "changed ADRP"),
        ("payment using divisor five", 43, _mul(6, 5, 11, high=True), "wrong instruction"),
        ("stale payment fee", 66, capture._memory(25, 21, 0, load=False), "wrong instruction"),
        ("swapped receipt amount", 80, words[81], "wrong instruction"),
        ("skip the waiver draw", 116, 0x54000008 | (124-116) << 5 | 1, "changed branch"),
        ("wrong zero-divisor target", 117, 0xb4000006 | (124-117) << 5, "changed branch"),
    ):
        changed = words.copy()
        changed[index] = word
        reject(label, decode, changed, reason)

    image = capture.driver.arm.Image(run / "measure")
    require(sha256(image.data).hexdigest() == record["image_sha256"], "changed generator image")
    constants(_table(image))
    section = image._section("__TEXT", "__const")
    for label, changed in (("unbacked vectors", replace(section, backed=False)),
                           ("last vector cut short", replace(section, size=TABLE+47-section.addr))):
        variant = copy(image)
        variant.sections = [changed if s == section else s for s in image.sections]
        reject(label, _table, variant, "outside immutable constants")
    for label, address in (("overlapping fixup", TABLE - 4), ("last vector fixup", TABLE + 40)):
        variant = copy(image)
        variant.patches = image.patches | {address}
        reject(label, _table, variant, "fixup in generator vectors")
    return rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, required=True, help="measured delta-run directory")
    parser.add_argument("--controls", action="store_true", help="also test structural and operand changes")
    args = parser.parse_args()
    result = check(args.run)
    if args.controls:
        result["controls"] = controls(args.run)
    print(json.dumps(result, indent=2, sort_keys=True))
