"""Independent one-instruction effects for the measured ARM64 code.

Use decoded Capstone operands throughout, including register widths,
pre/post-index addressing, condition aliases and absolute branch targets.
This file has no dependency on the audited decoder. The only data-memory
inputs are the ordered, little-endian read values at the indicated addresses.
The instruction subset is for the exact pinned bytes in isa_crosscheck.py.
"""
from dataclasses import dataclass

from capstone import arm64_const as arm
import z3 as z


class Difference(ValueError):
    """A specific discrepancy, not a decoder, solver or emulator failure."""


def check(ok, message):
    if not ok:
        raise ValueError(message)


def const(n, width=64):
    return z.BitVecVal(n, width)


def resize(term, bits):
    if term.size() < bits:
        return z.ZeroExt(bits - term.size(), term)
    if term.size() > bits:
        return z.Extract(bits - 1, 0, term)
    return term


def bit(term, i):
    return z.Extract(i, i, term) == 1


def register(name):
    """The names X29/X30 in Capstone are FP/LR, Wn and Dn alias Xn and Qn."""
    if name in ("sp", "fp", "lr"):
        return {"sp": "sp", "fp": "x29", "lr": "x30"}[name], 64
    bank, n = name[0], name[1:]
    if bank in "xw":
        return "x" + n, 32 if bank == "w" else 64
    check(bank in "vqd", f"unsupported register {name}")
    return "q" + n, 64 if bank == "d" else 128


def width(key):
    if key == "nzcv":
        return 4
    return 128 if key.startswith("q") else 64


def lane(x, index, size):
    return z.Extract((index + 1) * size - 1, index * size, x)


def combine(count, term):
    return z.Concat(*[term(i) for i in reversed(range(count))])


@dataclass(frozen=True)
class Access:
    write: bool
    address: z.BitVecRef
    value: z.BitVecRef

    @property
    def size(self):
        return self.value.size() // 8


class Effects:
    """The inputs are fresh per instruction. Every unlisted register is preserved."""
    def __init__(self, ins):
        self.ins = ins
        self.inputs = {}
        self.changes = {"pc": const(ins.address + 4)}
        self.memory = []
        self.base = self.index = None
        self.conditional = False
        self.interpret(ins.mnemonic, ins.operands)

    def get(self, key):
        if key not in self.inputs:
            self.inputs[key] = z.BitVec("pre_" + key, width(key))
        return self.inputs[key]

    def read(self, key):
        name, size = register(self.ins.reg_name(key))
        return const(0, size) if name == "xzr" else resize(self.get(name), size)

    def put(self, reg, value):
        name, size = register(self.ins.reg_name(reg))
        check(name != "xzr" and name not in self.changes, "invalid or aliased destination")
        self.changes[name] = resize(resize(value, size), width(name))

    def operand(self, op, size=64):
        check(op.type in (arm.ARM64_OP_REG, arm.ARM64_OP_IMM) and op.ext == 0,
              "unexpected input operand")
        check(op.shift.type in (0, arm.ARM64_SFT_LSL), "unsupported operand shift")
        val = self.read(op.reg) if op.type == arm.ARM64_OP_REG else const(op.imm, size)
        return val << op.shift.value if op.shift.value else val

    def condition(self):
        flags = self.get("nzcv")
        zero, carry = bit(flags, 2), bit(flags, 1)
        return {
            arm.ARM64_CC_EQ: zero, arm.ARM64_CC_NE: z.Not(zero),
            arm.ARM64_CC_HS: carry, arm.ARM64_CC_LO: z.Not(carry),
            arm.ARM64_CC_HI: z.And(carry, z.Not(zero)),
        }[self.ins.cc]

    def flags(self, value, carry, overflow):
        self.changes["nzcv"] = z.Concat(
            z.Extract(value.size()-1, value.size()-1, value),
            z.If(value == 0, const(1, 1), const(0, 1)),
            z.If(carry, const(1, 1), const(0, 1)),
            z.If(overflow, const(1, 1), const(0, 1)))

    def arithmetic(self, op, args):
        """Add/subtract in a widened signed domain. Carry uses unsigned comparisons."""
        a = self.operand(args[0])
        size = a.size()
        b = self.operand(args[1], size)
        sub = op in ("cmp", "ccmp", "subs", "sub")
        if sub:
            result = a - b
            signed = z.SignExt(1, a) - z.SignExt(1, b)
            carry = z.UGE(a, b)
        else:
            cin = bit(self.get("nzcv"), 1) if op in ("adc", "adcs") else z.BoolVal(False)
            delta = z.If(cin, const(1, size), const(0, size))
            result = a + b + delta
            signed = z.SignExt(1, a) + z.SignExt(1, b) + z.ZeroExt(1, delta)
            carry = z.Or(z.ULT(result, a), z.And(cin, result == a))
        if self.ins.update_flags:
            self.flags(result, carry, signed != z.SignExt(1, result))
        if op == "ccmp":
            self.changes["nzcv"] = z.If(self.condition(), self.changes["nzcv"], const(args[2].imm, 4))
        return result

    def transfer(self, op, args):
        pair = op in ("stp", "ldp")
        mem = args[2 if pair else 1]
        check(mem.type == arm.ARM64_OP_MEM and not mem.ext and
              mem.shift.type in (0, arm.ARM64_SFT_LSL), "unexpected addressing mode")
        self.base = register(self.ins.reg_name(mem.mem.base))[0]
        addr = self.get(self.base) + mem.mem.disp
        if mem.mem.index:
            self.index = register(self.ins.reg_name(mem.mem.index))[0]
            addr = addr + (self.get(self.index) << mem.shift.value)
        if self.ins.writeback:
            updated = self.get(self.base) + (1 if op == "ld1r" else args[-1].imm) \
                if self.ins.post_index else addr
            self.put(mem.mem.base, updated)
        for arg in args[:2 if pair else 1]:
            if op.startswith("st"):
                value = self.read(arg.reg)
                if op == "sturb":
                    value = resize(value, 8)
            else:
                _, bits = register(self.ins.reg_name(arg.reg))
                size = 8 if op in ("ldrb", "ld1r") else bits
                value = z.BitVec("read" + str(len(self.memory)), size)
                self.put(arg.reg, z.RepeatBitVec(16, value) if op == "ld1r" else value)
            self.memory.append(Access(op.startswith("st"), addr, value))
            addr = addr + value.size() // 8

    def vector(self, op, args):
        a = self.operand(args[1])
        if op == "ushll" or op == "ushll2":
            size = {arm.ARM64_VAS_8H: 8, arm.ARM64_VAS_4S: 16, arm.ARM64_VAS_2D: 32}[args[0].vas]
            half = lane(a, int(op == "ushll2"), 64)
            return combine(64 // size, lambda i: z.ZeroExt(size, lane(half, i, size)) << args[2].imm)
        if op == "dup":
            return z.Concat(a, a)
        if op == "addp":
            return lane(a, 0, 64) + lane(a, 1, 64)
        b = self.operand(args[2])
        if op == "ext":
            shift = args[3].imm * 8
            return z.LShR(a, shift) | (b << (128 - shift))
        if op == "cmeq":
            return combine(16, lambda i: z.If(lane(a, i, 8) != lane(b, i, 8),
                                              const(0, 8), const(-1, 8)))
        check(op == "add" and args[0].vas == arm.ARM64_VAS_2D, "unexpected vector operation")
        return combine(2, lambda i: lane(a, i, 64) + lane(b, i, 64))

    def interpret(self, op, args):
        if op in ("stp", "str", "stur", "sturb", "ldp", "ldr", "ldur", "ldrb", "ld1r"):
            self.transfer(op, args)
            return
        if op == "ret":
            check(not args, "nonstandard return")
            self.changes["pc"] = self.get("x30")
            return
        if op in ("b", "bl"):
            if op == "bl":
                self.changes["x30"] = self.changes["pc"]
            self.changes["pc"] = const(args[0].imm)
            return
        if op.startswith("b.") or op in ("cbnz", "cbz", "tbnz"):
            self.conditional = True
            if op.startswith("b."):
                pred = self.condition()
            elif op == "tbnz":
                pred = bit(self.operand(args[0]), args[1].imm)
            else:
                pred = (self.operand(args[0]) == 0) == (op == "cbz")
            self.changes["pc"] = z.If(pred, const(args[-1].imm), self.changes["pc"])
            return
        if op in ("cmp", "cmn", "ccmp"):
            self.arithmetic(op, args)
            return
        if op == "tst":
            a = self.operand(args[0])
            self.flags(a & self.operand(args[1], a.size()), False, False)
            return

        dest = args[0].reg
        if op in ("movi", "mov", "fmov"):
            value = self.operand(args[1])
        elif op == "movk":
            value = (self.read(dest) & ~(0xffff << args[1].shift.value)) | self.operand(args[1], 32)
        elif op == "mvn":
            value = ~self.operand(args[1])
        elif op in ("cinc", "cset"):
            value = self.operand(args[1]) if op == "cinc" else const(0, 32)
            value = z.If(self.condition(), value + 1, value)
        elif op in ("csinc", "csel"):
            value = z.If(self.condition(), self.operand(args[1]),
                         self.operand(args[2]) + int(op == "csinc"))
        elif op == "and":
            a = self.operand(args[1])
            value = a & self.operand(args[2], a.size())
        elif op in ("lsr", "lsl"):
            a = self.operand(args[1])
            value = z.LShR(a, args[2].imm) if op == "lsr" else a << args[2].imm
        elif op in ("add", "adds", "sub", "subs", "adc", "adcs") and not args[0].vas:
            value = self.arithmetic(op, args[1:])
        else:
            value = self.vector(op, args)
        self.put(dest, value)
