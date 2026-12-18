"""Decode the Apple ARM64 bounded reservation and cleanup subset.

decode(pc, w) returns one of the following tuples. A slash separates
opcodes. Operands are integers except mode ('plain', 'pre', 'post').
Registers retain their five-bit numbers, including SP/ZR encoding 31.
Offsets and sizes are in bytes. Size 16 means a Q register. Unsigned
scaled and signed unscaled transfers share the same byte-offset form.
Branch targets are absolute addresses. Conditions use A64 numbering.

    (b/bl, target)                  (ret, 30)
    (cond, condition, target)       (cbz/cbnz, rt, bits, target)
    (tbnz, rt, bit, target)
    (stp/ldp, rt, rt2, rn, offset, size, mode)
    (ldr/str, rt, rn, offset, size) (strx, rt, rn, rm)  # X, no shift
    (imm, rd, unsigned_value)       (mov, rd, rm)
    (addi/subi, rd, rn, immediate)  (cmpi/cmni, rn, immediate)
    (sub/adds/mul/umulh, rd, rn, rm)
    (cmp, rn, rm)                   (csel, rd, rn, rm, condition)
    (zero, vd)                      (fmov/ins, vd, rn)

FMOV sets D from X and clears the upper lane. INS replaces that lane.
Unsupported encodings raise ValueError. The caller checks image identity
and handles external transfers at the import stub entries.
"""

_MASK = (1 << 64) - 1
_PAIRS = {
    0xa9000000: ("stp", 8, "plain"),
    0xa9400000: ("ldp", 8, "plain"),
    0xa9800000: ("stp", 8, "pre"),
    0xa8c00000: ("ldp", 8, "post"),
    0xad000000: ("stp", 16, "plain"),
}
_UNSCALED = {
    0xb8400000: ("ldr", 4),
    0xf8400000: ("ldr", 8),
    0x3cc00000: ("ldr", 16),
    0x3c800000: ("str", 16),
}
_REGISTER = {
    0xcb000000: "sub",
    0xab000000: "adds",
    0x9b007c00: "mul",
    0x9bc07c00: "umulh",
    0xf8206800: "strx",
}


def _signed(value, bits):
    sign = 1 << (bits - 1)
    return (value & (sign - 1)) - (value & sign)


def decode(pc: int, w: int) -> tuple:
    if type(pc) is not int or not 0 <= pc <= _MASK or pc & 3:
        raise ValueError("invalid instruction address")
    if type(w) is not int or not 0 <= w < 1 << 32:
        raise ValueError("invalid instruction word")

    d, n, m = w & 31, (w >> 5) & 31, (w >> 16) & 31
    if w == 0xd65f03c0:
        return "ret", 30
    if w & 0xfc000000 in (0x14000000, 0x94000000):
        return ("bl" if w >> 31 else "b"), (pc + 4 * _signed(w, 26)) & _MASK
    if w & 0xff000010 == 0x54000000 and d in (0, 1, 2, 3, 8, 9):
        return "cond", d, (pc + 4 * _signed(w >> 5, 19)) & _MASK
    if w >> 24 in (0xb4, 0xb5, 0x35):
        op = "cbnz" if w & (1 << 24) else "cbz"
        return op, d, (64 if w >> 31 else 32), (pc + 4 * _signed(w >> 5, 19)) & _MASK
    if w >> 24 == 0x37:
        return "tbnz", d, (w >> 19) & 31, (pc + 4 * _signed(w >> 5, 14)) & _MASK

    top = w & 0xffc00000
    if top in _PAIRS:
        op, size, mode = _PAIRS[top]
        other = (w >> 10) & 31
        if op == "ldp" and d == other or mode != "plain" and n != 31 and n in (d, other):
            raise ValueError("overlapping pair registers")
        return op, d, other, n, size * _signed(w >> 15, 7), size, mode
    k = (w >> 10) & 0xfff
    if top in (0xf9000000, 0xf9400000):
        return ("str" if top == 0xf9000000 else "ldr"), d, n, 8 * k, 8
    unscaled = w & 0xffe00c00
    if unscaled in _UNSCALED:
        op, size = _UNSCALED[unscaled]
        return op, d, n, _signed(w >> 12, 9), size

    if top in (0x91000000, 0xd1000000):
        return ("addi" if top == 0x91000000 else "subi"), d, n, k
    if d == 31 and top in (0xf1000000, 0xb1000000):
        return ("cmpi" if top == 0xf1000000 else "cmni"), n, k
    reg = w & 0xffe0fc00
    if reg in _REGISTER:
        return _REGISTER[reg], d, n, m
    if reg == 0xeb000000 and d == 31:
        return "cmp", n, m
    if reg in (0x9a803000, 0x9a808000):
        return "csel", d, n, m, (w >> 12) & 15
    if reg == 0xaa000000 and n == 31:
        return "mov", d, m

    # MOVZ with observed shifts 0 and 48, and MOVN Xd, #0.
    if w & 0xffe00000 in (0x52800000, 0xd2800000, 0xd2e00000):
        return "imm", d, ((w >> 5) & 0xffff) << (16 * ((w >> 21) & 3))
    if w & 0xffffffe0 == 0x92800000:
        return "imm", d, _MASK
    if w & 0xffffffe0 == 0x6f00e400:
        return "zero", d
    if w & 0xfffffc00 == 0x9e670000:
        return "fmov", d, n
    if w & 0xfffffc00 == 0x4e181c00:
        return "ins", d, n
    raise ValueError(f"unsupported reservation instruction {w:#010x} at {pc:#x}")
