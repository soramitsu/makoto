"""Check the linked Rust record_batch adapter in the NiuePay benchmark.

This is an exact instruction template for one optimized Darwin ARM64 layout.
Re-encode every word, including branch targets, before emitting the guard
term. The Rust calling convention and Vec field offsets below are assumptions
about this build, not portable Rust layout guarantees.
"""

import hashlib
from pathlib import Path
import struct

if __package__:
    from . import arm
else:
    import arm


WRAPPER = "_4main6corpus3ffi12record_batch"
WORDS = 77
FRAME, FP, SP = 160, 29, 31
FP_OFFSET = FRAME - 16
STRIDES = (1, 8, 8, 8, 8, 8, 8, 1)
require = arm.require


def linked(path):
    image = arm.Image(path)
    names = [name for name in image._symbols if name.endswith(WRAPPER)]
    require(len(names) == 1, "missing or ambiguous Rust record_batch adapter")

    def body(name):
        addr, raw = image.symbol(name)
        require(addr % 4 == 0 and image.function(addr) == (name, raw), "ambiguous function entry")
        require(not any(addr - 8 < p < addr + len(raw) for p in image.patches),
                "runtime patch in adapter or batch instructions")
        return addr, raw

    start, raw = body(names[0])
    target, _ = body(arm.SYMBOL)
    return start, target, raw


def project(start, target, raw):
    require(len(raw) == 4 * WORDS, "unsupported adapter extent")
    words = struct.unpack(f"<{WORDS}I", raw)
    pc = 0
    guards = []

    def instruction(expected, mnemonic):
        nonlocal pc
        require(words[pc] == expected, f"adapter instruction {pc} expected {mnemonic}")
        pc += 1

    def branch(cond, dest):
        instruction(0x54000000 | ((dest - pc) & 0x7ffff) << 5 | cond, "B.cond")

    def mov(dst, src):
        instruction(0xaa0003e0 | src << 16 | dst, "MOV X")

    def compare(a, b):
        instruction(0xeb00001f | b << 16 | a << 5, "CMP X")

    def column(dst, index, offset):
        # x8 holds &Columns. Vec slots have stride 24, data +8 and length +16.
        scaled = (24 * index + offset) // 8
        instruction(0xf9400000 | scaled << 10 | 8 << 5 | dst, "LDR X")

    # Entry x0 = &mut Totals, x1 = &Columns, x2 = lo, x3 = hi. SUBS puts
    # hi - lo in x9. B.HS tests no borrow. A reversed range and all length
    # mismatches take the same frameless return at word 2.
    instruction(0xeb000000 | 2 << 16 | 3 << 5 | 9, "SUBS x9, x3, x2")
    branch(2, 5)
    guards.append("lo ≤ hi")
    instruction(0x52800000 | 7 << 5 | 1, "MOV w1, #7")
    instruction(0xd2800000, "MOV x0, #0")
    instruction(0xd65f03c0, "RET")

    # The two other rejecting edges skip the call and jump directly to
    # MOV x0, x4 at word 75. At those edges x4 = 0 and w1 = 7.
    mov(8, 1)
    instruction(0xd2800004, "MOV x4, #0")
    instruction(0x52800000 | 7 << 5 | 1, "MOV w1, #7")
    instruction(0xd3400000 | 16 << 16 | 63 << 10 | 9 << 5 | 10, "LSR x10, x9, #16")
    instruction(0xb5000000 | (75 - pc) << 5 | 10, "CBNZ x10")
    guards.append("(hi - lo) >>> 16 = 0")
    column(10, 0, 16)
    compare(3, 10)
    branch(8, 75)  # B.HI, unsigned hi > kind.len
    guards.append("hi ≤ n.kind")
    for i, field in enumerate(arm.NAMES[1:], 1):
        column(11, i, 16)
        compare(11, 10)
        branch(1, 2)  # B.NE
        guards.append(f"n.{field} = n.kind")

    def adjust(dst, base, offset):
        op = 0x91000000 if offset >= 0 else 0xd1000000
        instruction(op | abs(offset) << 10 | base << 5 | dst, "ADD/SUB immediate")

    def pair(op, first, second, base, offset):
        # Signed 7-bit scaled offset, no writeback.
        instruction(op | ((offset // 8) & 127) << 15 | second << 10 | base << 5 | first,
                    "STP/LDP X")

    # Only the all-valid path allocates. It leaves x0 and x19..x28 untouched.
    adjust(SP, SP, -FRAME)
    pair(0xa9000000, FP, 30, SP, FP_OFFSET)
    adjust(FP, SP, FP_OFFSET)

    # Reload each vector's base and add lo * stride. x12 is first the scaled
    # index, then the flags pointer. x8 must remain the column base until the
    # final load, so flags are loaded before assessed_fee.
    pointers = (10, 11, 13, 14, 15, 16, 8, 12)
    for i, reg in enumerate(pointers):
        if i == 6:
            column(17, 7, 8)
        if i != 7:
            column(reg, i, 8)
        if i == 1:
            instruction(0xd3400000 | 61 << 16 | 60 << 10 | 2 << 5 | 12, "LSL x12, x2, #3")
        base = 17 if i == 7 else reg
        index = 2 if STRIDES[i] == 1 else 12
        instruction(0x8b000000 | index << 16 | base << 5 | reg, "ADD data, index")

    # SP+0 holds the ninth argument. SP+16..143 hold eight disjoint pairs
    # (adjusted data pointer, x9), just below the saved FP and LR.
    def slot(i):
        offset = 16 * (i + 1)
        return (SP, offset) if i < 4 else (FP, offset - FP_OFFSET)

    for i, reg in enumerate(pointers):
        pair(0xa9000000, reg, 9, *slot(i))
    adjust(8, *slot(7))
    instruction(0xf9000000 | SP << 5 | 8, "STR x8, [sp]")
    for i in range(7):
        adjust(i + 1, *slot(i))

    call = start + 4 * pc
    delta = target - call
    require(delta % 4 == 0 and -(1 << 27) <= delta < (1 << 27), "BL target out of range")
    instruction(0x94000000 | ((delta // 4) & 0x3ffffff), "BL record_batch")
    # The callee restores SP and callee-saved registers. Its accepted count
    # passes via x4 back to x0. No subsequent operation changes its code in w1.
    mov(4, 0)
    pair(0xa9400000, FP, 30, SP, FP_OFFSET)
    adjust(SP, SP, FRAME)
    mov(0, 4)
    instruction(0xd65f03c0, "RET")
    require(pc == WORDS and len(guards) == 10, "incomplete adapter coverage")

    expression = "some (hi - lo)"
    for test in reversed(guards):
        expression = f"(if {test} then {expression} else none)"
    return {
        "expression": expression, "instructions": pc, "paths": len(guards) + 1,
        "start": hex(start), "call": hex(call), "target": hex(target),
        "sha256": hashlib.sha256(raw).hexdigest(), "frame_bytes": FRAME,
        "descriptors": [{"column": name, "stride": stride, "stack_offset": 16 * (i + 1)}
                        for i, (name, stride) in enumerate(zip(arm.NAMES, STRIDES))],
        "requires": [
            "Darwin ARM64 x0 Totals, x1 Columns, x2 lo, x3 hi, valid link register",
            "Eight stable 24-byte Vec slots in column order, data at +8 and u64 length at +16",
            "Naturally aligned readable vectors over nonwrapping declared ranges, "
            "no access required at an empty slice pointer",
            "Exclusive initialized Totals disjoint from the columns and their data",
            f"16-byte-aligned SP with {FRAME} private writable bytes plus the callee frame",
        ],
    }


def lift(image_path: Path):
    return project(*linked(image_path))


def check_mutations(image_path: Path):
    """Cover each opcode, register, displacement and immediate in the real wrapper."""
    start, target, raw = linked(image_path)
    project(start, target, raw)
    for bit in range(len(raw) * 8):
        changed = bytearray(raw)
        changed[bit // 8] ^= 1 << (bit % 8)
        try:
            project(start, target, changed)
        except ValueError as exc:
            if f"instruction {bit // 32} expected" not in str(exc):
                raise
        else:
            raise ValueError(f"accepted adapter bit mutation {bit}")
    for changed_target, body in ((target + 4, raw), (target, raw[:-4]), (target, raw + raw[-4:])):
        try:
            project(start, changed_target, body)
        except ValueError:
            continue
        raise ValueError("accepted changed adapter target or extent")
    return {"wrapper_bit_mutations": len(raw) * 8, "wrapper_binding_mutations": 3}
