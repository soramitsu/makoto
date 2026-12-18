"""Small symbolic ARM64 machine for the guarded NiuePay batch.

The program comes from the linked symbol. No assembly text, external
disassembler or offsets inferred from a source loop drive execution.
Only initialized locations may be read. Pointers identify separate ABI
objects with nonwrapping addresses. The data columns may alias one
another because none can be written.
"""
from dataclasses import dataclass
from copy import copy
import z3 as z


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bv(value, width=64):
    return z.BitVecVal(value, width)


def low(x, bits):
    return x if x.size() == bits else z.Extract(bits - 1, 0, x)


def extend(x, bits=64):
    return x if x.size() == bits else z.ZeroExt(bits - x.size(), x)


def lane(x, i, bits):
    return z.Extract((i + 1)*bits - 1, i*bits, x)


def packed(xs):
    return z.Concat(*reversed(xs))


def signed(x, bits):
    return (x ^ (1 << (bits - 1))) - (1 << (bits - 1))


def branch(pc, condition, delta, bits):
    # Only RET may produce the terminal marker -1, including on a taken
    # conditional edge. The path walker checks the upper bound.
    target = pc + signed(delta, bits)
    require(target >= 0, "branch before function")
    return condition, target


@dataclass(frozen=True)
class Address:
    obj: str
    index: int = 0
    offset: int = 0


SP = Address("stack")
LEDGER = Address("totals")
SAVED = list(range(19, 31))
SIMD = list(range(8, 16))


class CPU:
    def __init__(self, lengths, opening, row, index, frame):
        self.frame = frame
        self.lengths = lengths
        self.opening = opening
        self.row, self.index = row, index
        self.sp = 0
        self.x = {0: LEDGER, **{r: Address("desc", r - 1) for r in range(1, 8)}}
        self.x.update({r: z.BitVec(f"saved_x{r}", 64) for r in SAVED})
        self.v = {r: z.BitVec(f"saved_d{r}", 64) for r in SIMD}
        self.stack = {0: Address("desc", 7)}
        self.out = {}
        self.zero = self.carry = None
        self.path = []
        self.safety = []
        self.reads = set()
        self.floor = 0
        self.kinds = [z.BitVec(f"kind_{j}", 8) for j in range(257)]

    def fork(self):
        twin = copy(self)
        for f in ("x", "v", "stack", "out", "path", "safety", "reads"):
            setattr(twin, f, getattr(self, f).copy())
        return twin

    def read(self, r, width=64):
        if r == 31:
            return bv(0, width)
        require(r in self.x and r != 18, f"undefined or reserved x{r}")
        x = self.x[r]
        if isinstance(x, Address):
            require(width == 64, "pointer truncation")
            return x
        return low(x, width)

    def write(self, r, value):
        require(r not in (18, 31), f"invalid destination x{r}")
        self.x[r] = value if isinstance(value, Address) else extend(value)

    def base(self, r):
        p = SP if r == 31 else self.read(r)
        require(isinstance(p, Address), "untyped address")
        return p

    def adjust(self, delta):
        self.sp += delta
        self.floor = min(self.floor, self.sp)
        require(-self.frame <= self.sp <= 0 and self.sp % 16 == 0, "stack pointer out of range")
        if delta > 0:
            self.stack = {p: x for p, x in self.stack.items() if p >= self.sp}

    def slot(self, addr, offset, value=None):
        """One naturally aligned eight-byte transfer."""
        at = addr.offset + offset
        require(at % 8 == 0, "misaligned slot")
        if addr == SP:
            at += self.sp
            require(self.sp <= at <= 0, "stack access outside allocated region")
            if value is not None:
                require(at < 0, "caller stack overwrite")
                self.stack[at] = value
            require(at in self.stack, f"uninitialized stack slot {at}")
            return self.stack[at]
        if addr.obj == "desc" and value is None:
            require(at in (0, 8), "descriptor overread")
            return Address("data", addr.index) if at == 0 else self.lengths[addr.index]
        require(addr == LEDGER and 0 <= at < 96, "invalid ledger access")
        if value is not None:
            require(z.is_bv(value) and value.size() == 64, "untyped publication")
            self.out[at] = value
        return self.out.get(at, self.opening[at // 8])

    def transfer(self, load, bank, r, addr, off):
        if bank == "x":
            if load:
                self.write(r, self.slot(addr, off))
            else:
                self.slot(addr, off, self.read(r))
            return
        if bank == "q" and addr.obj == "data":
            require(load and addr.index == 0, "unexpected vector access")
            start = addr.offset + off
            require(0 <= start <= 241, "unexpected selector range")
            self.safety.append(z.UGE(self.lengths[0], start + 16))
            self.reads.update(range(start, start + 16))
            self.v[r] = packed(self.kinds[start:start+16])
            return
        require(addr == SP and bank in ("q", "d"), "vector access outside stack")
        if load:
            x = self.slot(addr, off)
            self.v[r] = z.Concat(self.slot(addr, off + 8), x) if bank == "q" else x
        else:
            self.slot(addr, off, low(self.v[r], 64))
            if bank == "q":
                self.slot(addr, off + 8, lane(self.v[r], 1, 64))

    def condition(self, code):
        if code in (0, 1):
            test = self.zero
        elif code in (2, 3):
            test = self.carry
        elif code in (8, 9):
            test = z.And(self.carry, z.Not(self.zero))
        else:
            raise ValueError(f"unsupported condition {code}")
        require(test is not None, "uninitialized flags")
        return z.Not(test) if code & 1 else test

    def alu(self, x, y, sub, flags, carry=False):
        width = x.size()
        if sub:
            if flags:
                self.zero, self.carry = x == y, z.UGE(x, y)
            return x - y
        a = extend(x, width + 1)
        b = extend(y, width + 1)
        c = z.If(self.carry, bv(1, width+1), bv(0, width+1)) if carry else 0
        wide = a + b + c
        result = low(wide, width)
        if flags:
            self.zero = result == 0
            self.carry = lane(wide, width, 1) == 1
        return result

    def step(self, pc, w):
        """Return None for fallthrough, (condition, destination) for control flow."""
        d, a, b = w & 31, (w >> 5) & 31, (w >> 16) & 31
        imm = (w >> 10) & 4095
        width = 64 if w >> 31 else 32
        op = w & 0x7fffffff
        reg = w & 0xffe0fc00
        if w == 0xd65f03c0:
            return True, -1
        if w >> 26 == 5:
            return branch(pc, True, w & 0x3ffffff, 26)
        delta = (w >> 5) & 0x7ffff
        if w & 0xff000010 == 0x54000000:
            return branch(pc, self.condition(w & 15), delta, 19)
        if op >> 24 in (0x34, 0x35):
            # An object tag has no numeric address. Comparing the Python
            # object to zero would silently force the nonzero path.
            value = self.read(d, width)
            require(z.is_bv(value), "branch on opaque address")
            zero = value == 0
            return branch(pc, z.Not(zero) if w & (1 << 24) else zero, delta, 19)
        if w & 0xfff80000 == 0x37000000:
            value = self.read(d)
            require(z.is_bv(value), "branch on opaque address")
            return branch(pc, low(value, 1) == 1, delta & 0x3fff, 14)

        if reg in (0x38606800, 0xf8607800):
            p = self.base(a)
            require(p.obj == "data" and p.offset == 0 and self.index is not None, "bad column")
            require((reg == 0x38606800) == (p.index in (0, 7)), "column stride or width")
            idx = self.read(b)
            self.safety.extend((idx == self.index, z.ULT(idx, self.lengths[p.index])))
            self.write(d, self.row[p.index])
        elif w & 0xffc00000 in (0xf9000000, 0xf9400000, 0x3d800000, 0x3dc00000):
            bank = "x" if width == 64 else "q"
            self.transfer(w & (1 << 22), bank, d, self.base(a), imm * (8 if bank == "x" else 16))
        elif w & 0xffe00c00 == 0x3cc00000:
            self.transfer(True, "q", d, self.base(a), signed((w >> 12) & 511, 9))
        elif w & 0xffc00000 in (0xa9000000, 0xa9400000, 0x6d000000, 0x6d400000,
                                  0x6d800000, 0x6cc00000, 0xad000000, 0xad400000):
            mode = w >> 23 & 3
            bank = {0xa9: "x", 0x6c: "d", 0x6d: "d", 0xad: "q"}[w >> 24]
            size = 16 if bank == "q" else 8
            delta = signed((w >> 15) & 127, 7) * size
            second = (w >> 10) & 31
            require(d != second and (mode == 2 or a == 31), "overlap or non-stack writeback")
            if mode == 3:
                self.adjust(delta)
            addr = self.base(a)
            for j, r in enumerate((d, second)):
                self.transfer(w & (1 << 22), bank, r, addr, (delta if mode == 2 else 0) + j*size)
            if mode == 1:
                self.adjust(delta)
        elif w & 0xffe0ffe0 in (0xaa0003e0, 0xaa2003e0):
            val = self.read(b)
            self.write(d, ~val if w & (1 << 21) else val)
        elif op & 0x7fe00000 == 0x52800000:
            self.write(d, bv((w >> 5) & 65535))
        elif w & 0xffc0fc00 == 0xd340fc00:
            self.write(d, z.LShR(self.read(a), b + ((w >> 16) & 32)))
        elif w & 0xffc00000 in (0x91000000, 0xd1000000) and a == d == 31:
            self.adjust(-imm if w & (1 << 30) else imm)
        elif op & 0x1f800000 == 0x11000000:
            require(a != 31 and (d != 31 or w & (1 << 29)), "unsupported SP arithmetic")
            arg = bv(imm << (12 if w & (1 << 22) else 0), width)
            value = self.alu(self.read(a, width), arg, w & (1 << 30) != 0, w & (1 << 29))
            if d != 31:
                self.write(d, value)
        elif reg & 0x1ffffc00 in (0x0b000000, 0x1a000000):
            adc = reg & 0x1ffffc00 == 0x1a000000
            sub = bool(w & (1 << 30))
            require(not (adc and sub), "unsupported SBC")
            result = self.alu(self.read(a, width), self.read(b, width), sub, w & (1 << 29), adc)
            if d != 31:
                self.write(d, result)
        elif op & 0x7fe0f800 in (0x1a800000, 0x1a801000, 0x1a802000, 0x1a803000):
            cond = self.condition((w >> 12) & 15)
            self.write(d, z.If(cond, self.read(a, width), self.read(b, width) + ((w >> 10) & 1)))
        elif op & 0x7fe00410 == 0x7a400000:
            test = self.condition((w >> 12) & 15)
            arg = bv(b, width) if w & 2048 else self.read(b, width)
            self.alu(self.read(a, width), arg, True, True)
            self.zero = z.If(test, self.zero, bool(w & 4))
            self.carry = z.If(test, self.carry, bool(w & 2))
        elif w & 0xffc00000 in (0x12000000, 0x72000000):
            require(imm < 31, "unsupported logical immediate")
            # Rd=31 is WZR for ANDS (TST), but WSP for AND. A masked
            # address cannot be represented as a constant stack adjustment.
            flags = w >> 29 == 3
            require(d != 31 or flags, "unsupported WSP destination")
            value = self.read(a, 32) & ((1 << (imm + 1)) - 1)
            if flags:
                self.zero, self.carry = value == 0, z.BoolVal(False)
            if d != 31:
                self.write(d, value)
        else:
            self.vector(w, reg, d, a, b)

    def vector(self, w, reg, d, a, b):
        fixed = w & 0xfffffc00
        if fixed == 0x4ddfc000:
            p = self.base(a)
            require(p == Address("data", 0), "unexpected replicated load")
            self.safety.append(z.UGT(self.lengths[0], 0))
            self.reads.add(0)
            self.v[d] = packed([self.kinds[0]] * 16)
            self.write(a, Address("data", 0, 1))
        elif reg == 0x6e007800:
            self.v[d] = z.Extract(247, 120, z.Concat(self.v[b], self.v[a]))
        elif reg == 0x6e208c00:
            self.v[d] = packed([z.If(lane(self.v[a], j, 8) == lane(self.v[b], j, 8),
                                    bv(255, 8), bv(0, 8)) for j in range(16)])
        elif fixed == 0x6e205800:
            self.v[d] = ~self.v[a]
        elif fixed & 0xbfffffff in (0x2f08a400, 0x2f10a400, 0x2f20a400):
            bits = (w >> 16) & 63
            count = 64 // bits
            start = count if w & (1 << 30) else 0
            self.v[d] = packed([extend(lane(self.v[a], j, bits), 2*bits)
                                for j in range(start, start + count)])
        elif fixed == 0x4e080c00:
            self.v[d] = packed([self.read(a)] * 2)
        elif reg == 0x4e201c00:
            self.v[d] = self.v[a] & self.v[b]
        elif reg == 0x4ea01c00:
            self.v[d] = self.v[a] | self.v[b]
        elif reg == 0x4ee08400:
            self.v[d] = packed([lane(self.v[a], j, 64) + lane(self.v[b], j, 64) for j in (0, 1)])
        elif fixed == 0x5ef1b800:
            self.v[d] = lane(self.v[a], 0, 64) + lane(self.v[a], 1, 64)
        elif fixed == 0x9e660000:
            self.write(d, low(self.v[a], 64))
        else:
            raise ValueError(f"unsupported instruction 0x{w:08x}")
