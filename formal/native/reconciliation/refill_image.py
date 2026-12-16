#!/usr/bin/env python3
"""Read the ARM64 receipt generator of the relinked bounded caller.

Resolve the six constant loads, both destinations of each split and the
stack writes from the instruction fields. Addresses are unslid. The frame
setup (FP = SP + 752), original seed in X21, push and loop edges belong
to the surrounding caller checks. No retained code is executed.
"""
import argparse
from copy import copy
from dataclasses import replace
import json
from pathlib import Path
import struct

if __package__:
    from . import seed_image as seed
else:
    import seed_image as seed

code, require = seed.capture, seed.require
BASE = 0x100000cb8
SETUP, FIRST, END = 53, 101, 185
TABLE = 0x10003ea20
FP, RECEIPT, RATES = 752, 416, 608


def _xor(dst, src, shift, *, right=True):
    return 0xca000000 | right << 22 | src << 16 | shift << 10 | src << 5 | dst


class _Fragment(seed._Reader):
    """Reuse the MOVZ/MOVK, rotated mask and reciprocal remainder readers."""
    def __init__(self, first, words):
        super().__init__(words)
        self.start = BASE + 4*first
        self.first = first
        self.stores = []

    def branch(self, kind, target):
        opcode = {"ls": 0x54000009, "hi": 0x54000008, "b": 0x14000000, "cbz_x8": 0xb4000008}
        self.branches.append([self.first + self.i, kind, target])
        self.jump(BASE + 4*target, opcode[kind])

    def finish_draw(self, temp, state, dst):
        # The first shift of draw two precedes the payment/maintenance split.
        self.need(_xor(temp, temp, 25, right=False), _xor(state, temp, 27),
                  seed._mul(dst, state, 22))

    def spill(self, lane, off):
        address = TABLE + 8*lane
        self.loads.append([self.first + self.i, address, off])
        self.page(8, address)
        self.need(code._memory(0, 8, address & 4095, size=16),
                  code._memory(0, 31, off, size=16, load=False))

    def store(self, offset, reg, *, size=8, pair=None):
        """Record caller word, receipt-relative offset and total bytes."""
        pos = RECEIPT + offset
        self.stores.append([self.first + self.i, offset, size if pair is None else size*2])
        if pair is not None:
            self.need(code._pair(reg, pair, 31, pos, vector=size == 16))
        elif size == 2:
            self.need(0x79000000 | (pos // 2) << 10 | 31 << 5 | reg)  # STRH
        elif size == 16 and offset % 16:
            self.need(0x3c800000 | offset << 12 | 24 << 5 | reg)  # STUR Q through X24
        else:
            self.need(code._memory(reg, 31, pos, size=size, load=False))


def setup(words):
    r = _Fragment(SETUP, words)
    r.constant(22, seed.FACTOR)
    r.need(code._add(24, 31, RECEIPT))
    r.pattern(26, 4, (4 * (1 << 64) + 1) // 5, patch=0)
    r.pattern(27, 4, seed.MASK // 5)
    r.spill(6, 64)
    r.spill(8, 48)
    r.spill(0, 112)
    r.constant(20, 1, bits=32)
    r.spill(10, 32)
    r.pattern(19, 2, (2 * (1 << 64) + 1) // 3, patch=0)
    r.spill(2, 96)
    r.spill(4, 80)
    r.done()
    return r.loads


def _payment(r):
    r.finish_draw(8, 8, 9)
    r.remainder(9, 10, 19, 1)
    r.need(code._add(9, 9, 1), _xor(8, 8, 12))
    r.finish_draw(8, 21, 8)
    r.need(seed._scaled(10, 9, 2),
           0xd3400000 | 63 << 16 | 62 << 10 | 10 << 5 | 10,  # LSL X10,X10,#1
           0x4f00e400 | 9 << 5)  # MOVI.16B V0,#9
    r.store(138, 0, size=16)
    r.store(122, 0, size=16)
    r.constant(11, 0x101, bits=32)
    r.store(120, 11, size=2)
    r.need(code._pair(2, 1, 31, 96, vector=True, load=True))
    r.store(64, 1, size=16)
    r.need(seed._mul(8, 8, 19))
    r.pattern(11, 2, seed.MASK // 3)
    r.need(seed._cmp(8, 11), 0x9a800000 | 10 << 16 | 9 << 12 | 31 << 5 | 8)  # CSEL LS
    r.store(80, 20, pair=8)
    r.store(96, 8)
    r.store(104, 31)
    r.store(112, 9)
    r.store(0, 31)
    r.need(code._memory(0, 31, 80, size=16))
    r.store(16, 2, size=16, pair=0)
    r.store(48, 9, pair=8)
    r.branch("b", END)


def _maintenance(r):
    # The two Q registers are reversed when copying the four tariffs
    # to FP-144. The fifth tariff is the immediate at FP-112.
    disp = RATES - FP
    r.need(code._pair(0, 1, 31, 48, vector=True, load=True),
           0xad000000 | ((disp // 16) & 127) << 15 | 29 << 5 | 1)
    r.constant(9, 1000, bits=32)
    r.need(0xf8000000 | ((disp + 32) & 511) << 12 | 29 << 5 | 9)
    r.finish_draw(8, 9, 8)
    r.remainder(8, 10, 26, 2)
    r.need(0xd1000000 | (-disp) << 10 | 29 << 5 | 10,
           0xf8607800 | 8 << 16 | 10 << 5 | 8, _xor(9, 9, 12))
    r.finish_draw(9, 21, 9)
    r.need(seed._mul(9, 9, 26), 0x93c00000 | 9 << 16 | 1 << 10 | 9 << 5 | 10,
           seed._mov(9, 8))
    r.pattern(11, 4, seed.MASK // 10, patch=3)
    r.need(seed._cmp(10, 11))
    r.branch("hi", 174)
    r.branch("cbz_x8", 266)
    r.need(_xor(9, 21, 12))
    r.finish_draw(9, 21, 9)
    r.need(0x9ac00800 | 8 << 16 | 9 << 5 | 10,  # UDIV X10,X9,X8
           0x9b008000 | 8 << 16 | 9 << 10 | 10 << 5 | 9,  # MSUB X9,X10,X8,X9
           seed._sub(10, 8, 9))
    r.store(120, 31, size=2)
    r.need(code._memory(0, 31, 112, size=16))
    r.store(64, 0, size=16)
    r.store(80, 20, pair=8)
    r.store(96, 9)
    r.store(104, 10)
    r.store(112, 31)
    r.need(code._memory(0, 31, 32, size=16))
    r.store(0, 0, size=16)
    r.store(16, 31)


def body(words):
    r = _Fragment(FIRST, words)
    r.need(_xor(8, 21, 12))
    r.finish_draw(8, 8, 9)
    r.need(seed._mul(9, 9, 26), _xor(8, 8, 12), seed._cmp(9, 27))
    r.branch("ls", 143)
    _payment(r)
    payment, r.stores = r.stores, []
    _maintenance(r)
    r.done()
    return {"branches": r.branches, "stores": {"payment": payment, "maintenance": r.stores}}


def _table(image):
    section = image._section("__TEXT", "__const")
    require(section.backed and section.addr <= TABLE and TABLE + 96 <= section.addr + section.size,
            "refill vectors outside immutable constants")
    require(not any(TABLE - 8 < p < TABLE + 96 for p in image.patches), "fixup in refill vectors")
    return list(struct.unpack("<12Q", image.read(TABLE, 96)))


def constants(table):
    require(table == [7, seed.MONTH, 1, 7, seed.MONTH, 1, 100, 200, 300, 500, 1, seed.MONTH + 1],
            "wrong refill vectors")


def _extract(program):
    require(program.is_file() and not program.is_symlink(), "missing bounded caller")
    image = code.driver.arm.Image(program)
    start, words = code._code(image, "6corpus7boundedKb1_EB4_")
    require(start == BASE and len(words) == 290, "wrong bounded caller extent")
    return image, words[SETUP:82], words[FIRST:END]


def check(program: Path) -> dict:
    image, initial, loop = _extract(program)
    spills, fields = setup(initial), body(loop)
    table = _table(image)
    constants(table)
    halves = list(struct.unpack("<24I", struct.pack("<12Q", *table)))

    def read_halves(items):
        constants(list(struct.unpack("<12Q", struct.pack("<24I", *items))))

    return {"setup": initial, "body": loop, "table": table, "spills": spills, **fields,
            "setup_start": BASE + 4*SETUP, "body_start": BASE + 4*FIRST, "body_end": BASE + 4*END,
            "table_address": TABLE, "receipt_offset": RECEIPT, "tariff_offset": RATES,
            "rejected_bits": code._changes(initial, setup) + code._changes(loop, body),
            "rejected_data_bits": code._changes(halves, read_halves)}


def controls(program: Path) -> list[str]:
    """Exercise malformed fragments, substituted operands and invalid mappings."""
    image, initial, loop = _extract(program)
    setup(initial)
    body(loop)
    table = _table(image)
    constants(table)
    rejected = []

    def reject(label, reader, candidate, reason):
        try:
            reader(candidate)
        except ValueError as exc:
            require(reason in str(exc), f"{label} failed for a different reason: {exc}")
            rejected.append(label)
        else:
            raise ValueError("accepted " + label)

    reject("truncated setup", setup, initial[:-1], "truncated instruction stream")
    reject("extra setup word", setup, initial + initial[:1], "trailing instructions")
    reject("truncated loop", body, loop[:-1], "truncated instruction stream")
    reject("extra loop word", body, loop + loop[:1], "trailing instructions")
    reject("short table", constants, table[:-1], "wrong refill vectors")
    reject("swapped tariffs", constants, table[:6] + table[8:10] + table[6:8] + table[10:],
           "wrong refill vectors")
    for label, pc, word, reason in (
        ("equivalent mask alias", 58, initial[58-SETUP] | 4 << 16, "changed logical immediate"),
        ("wrong constant page", 61, initial[61-SETUP] + 32, "changed ADRP"),
        ("swapped spill", 63, initial[66-SETUP], "wrong instruction"),
        ("overwrite x21", 103, _xor(21, 8, 27), "wrong instruction"),
        ("stale hash half", 124, loop[125-FIRST], "wrong instruction"),
        ("wrong quantity", 141, code._pair(8, 9, 31, RECEIPT+48), "wrong instruction"),
        ("reversed tariffs", 144, 0xad000000 | (119 << 15) | 1 << 10 | 29 << 5, "wrong instruction"),
        ("skip fourth draw", 166, 0x14000000 | (174-166), "changed branch"),
        ("wrong panic edge", 167, 0xb4000008 | (174-167) << 5, "changed branch"),
        ("wrong waiver", 174, seed._sub(10, 9, 8), "wrong instruction"),
    ):
        block, reader, first = (initial, setup, SETUP) if pc < FIRST else (loop, body, FIRST)
        changed = block.copy()
        changed[pc-first] = word
        reject(label, reader, changed, reason)

    section = image._section("__TEXT", "__const")
    for label, changed in (("unbacked vectors", replace(section, backed=False)),
                           ("partial final vector", replace(section, size=TABLE+95-section.addr))):
        variant = copy(image)
        variant.sections = [changed if s == section else s for s in image.sections]
        reject(label, _table, variant, "outside immutable constants")
    for label, address in (("overlapping fixup", TABLE - 4), ("final lane fixup", TABLE + 88)):
        variant = copy(image)
        variant.patches = set(image.patches) | {address}
        reject(label, _table, variant, "fixup in refill vectors")
    return rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True, help="bounded caller project file")
    parser.add_argument("--controls", action="store_true", help="also exercise structural changes")
    args = parser.parse_args()
    result = check(args.image)
    if args.controls:
        result["controls"] = controls(args.image)
    print(json.dumps(result, indent=2, sort_keys=True))
