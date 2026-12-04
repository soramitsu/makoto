"""Bit labels and disjoint address spaces for lifted SHA wrapper instructions."""

from dataclasses import dataclass
from flow import signed, words
from macho import require


@dataclass(frozen=True)
class Ptr:
    region: str
    offset: int = 0


@dataclass(frozen=True)
class OtherLength:
    """An arbitrary usize unequal to the only accepted output width."""

    excluded: int


def bits(x, n):
    if isinstance(x, int):
        return tuple((x >> i) & 1 for i in range(n))
    if isinstance(x, tuple):
        return (x + (0,) * n)[:n]
    return tuple((x, i) for i in range(n))


def pack(xs):
    if all(isinstance(b, int) for b in xs):
        return sum(b << i for i, b in enumerate(xs))
    if len(xs) == 64 and isinstance(xs[0], tuple) and isinstance(xs[0][0], (Ptr, OtherLength)):
        v = xs[0][0]
        if tuple(xs) == bits(v, 64):
            return v
    return tuple(xs)


def scalar(v):
    require(isinstance(v, int), "unexpected symbolic data in a control or memory index")
    return v


def plus(p, n):
    return Ptr(p.region, p.offset + scalar(n)) if isinstance(p, Ptr) else scalar(p) + scalar(n)


def shift(v, k, n, left):
    xs = bits(v, n)
    return pack(((0,) * k + xs)[:n] if left else (xs[k:] + (0,) * k)[:n])


def reverse(v, n):
    xs = bits(v, n)
    return pack(tuple(b for i in range(n - 8, -1, -8) for b in xs[i : i + 8]))


class Machine:
    step_limit = 1200

    def __init__(self, img, imports):
        self.img = img
        self.imports = imports
        self.sp = 0
        self.z = False
        self.c = False
        self.reg = {i: Ptr("saved", i) for i in range(19, 31)}
        self.reg[31] = 0
        for i in range(8, 16):
            self.reg[32 + i] = tuple((f"simd{i}", k) for k in range(128))
        self.memory = {}
        self.regions = {}
        self.mutable = set()
        self.seen = set()
        self.compressions = []
        self.call_count = 0

    def region(self, name, data, mutable=False):
        self.regions[name] = len(data)
        if mutable:
            self.mutable.add(name)
        for ix, v in enumerate(data):
            self.memory[name, ix] = bits(v, 8)
        return Ptr(name)

    def io(self, p, n, value=None):
        if isinstance(p, int):
            require(value is None, "write to linked text")
            if p in self.img.bind_names:
                require(
                    n == 8 and self.img.bind_names[p] == ("___stack_chk_guard", 1, 0), "unexpected import"
                )
                return Ptr("guard")
            return int.from_bytes(self.img.read(p, n), "little")
        require(isinstance(p, Ptr), "nonpointer memory access")
        if p.region == "guard":
            require(value is None and p.offset == 0 and n == 8, "bad canary access")
            return Ptr("guard-value")
        if p.region == "stack":
            require(self.sp <= p.offset and p.offset + n <= 0, "stack bounds")
        else:
            require(0 <= p.offset and p.offset + n <= self.regions[p.region], "object bounds")
            require(value is None or p.region in self.mutable, "write to immutable input")
        if value is None:
            return pack(tuple(v for i in range(n) for v in self.memory[p.region, p.offset + i]))
        bs = bits(value, 8 * n)
        for j in range(n):
            self.memory[p.region, p.offset + j] = bs[8 * j : 8 * j + 8]

    def bytes_at(self, p, n):
        return [self.io(plus(p, i), 1) for i in range(n)]

    def clear(self):
        self.call_count += 1
        for r in range(19):
            self.reg.pop(r, None)
        for r in range(32, 64):
            if 40 <= r < 48:
                self.reg[r] = bits(self.reg[r], 64) + tuple(
                    (f"undefined-high-{self.call_count}-{r}", k) for k in range(64)
                )
            else:
                self.reg.pop(r, None)
        self.reg[30] = Ptr("after-call")
        self.c = self.z = None

    def cut(self, addr, code, pc):
        return None

    def special(self, w, pc, r):
        raise ValueError(f"unknown SHA wrapper instruction {w:#x} at {pc:#x}")

    def call(self, target):
        if self.imports.get(target) == "_bzero":
            for i in range(scalar(self.reg[1])):
                self.io(plus(self.reg[0], i), 1, 0)
        else:
            require(target == self.compressor, "unexpected SHA wrapper call")
            state, block = self.reg[0], self.reg[1]
            require(
                isinstance(state, Ptr)
                and isinstance(block, Ptr)
                and (
                    state.region != block.region
                    or state.offset + self.width // 2 <= block.offset
                    or block.offset + self.width <= state.offset
                ),
                "overlapping SHA compression arguments",
            )
            self.compressions.append(
                (self.bytes_at(state, self.width // 2), self.bytes_at(block, self.width))
            )
            for i in range(self.width // 2):
                self.io(
                    plus(state, i), 1, tuple((f"hash{len(self.compressions)}", 8 * i + j) for j in range(8))
                )
        self.clear()

    def compare(self, a, b):
        if isinstance(a, OtherLength) or isinstance(b, OtherLength):
            if isinstance(b, OtherLength):
                a, b = b, a
            require(a.excluded == b, "comparison outside unequal-width class")
            self.z = False
            self.c = None
        elif isinstance(a, int) and isinstance(b, int):
            self.z, self.c = a == b, a >= b
        else:
            require(a == b, "symbolic comparison with undetermined result")
            self.z, self.c = True, True

    def cc(self, cc):
        if cc in (0, 1):
            require(self.z is not None, "undefined Z")
            return self.z if cc == 0 else not self.z
        require(self.c is not None, "undefined C")
        return {2: self.c, 3: not self.c, 8: self.c and not self.z, 9: not self.c or self.z}[cc]

    def run(self, addr, code):
        code = words(code)
        pc = 0
        for _ in range(self.step_limit):
            require(0 <= pc < len(code), "SHA wrapper invalid control flow")
            self.seen.add(pc)
            resume = self.cut(addr, code, pc)
            if resume is not None:
                pc = resume
                continue
            w = code[pc]
            d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31

            def base():
                return Ptr("stack", self.sp) if n == 31 else self.reg[n]

            r = self.reg
            if w == 0xD65F03C0:
                require(
                    self.sp == 0
                    and all(r.get(i) == Ptr("saved", i) for i in range(19, 31))
                    and all(
                        bits(r[32 + i], 64) == tuple((f"simd{i}", k) for k in range(64)) for i in range(8, 16)
                    ),
                    "SHA return ABI",
                )
                return
            if w >> 26 == 0x25:
                require(self.sp % 16 == 0, "unaligned Darwin call frame")
                self.call(addr + 4 * (pc + signed(w & 0x3FFFFFF, 26)))
            elif w >> 26 == 5:
                pc += signed(w & 0x3FFFFFF, 26)
                continue
            elif w & 0xFF000010 == 0x54000000:
                if self.cc(w & 15):
                    pc += signed(w >> 5 & 0x7FFFF, 19)
                    continue
            elif w & 0x7E000000 == 0x34000000:
                z = scalar(r[d]) & ((1 << (64 if w >> 31 else 32)) - 1) == 0
                if z != bool(w >> 24 & 1):
                    pc += signed(w >> 5 & 0x7FFFF, 19)
                    continue
            elif w & 0x3A000000 == 0x28000000:
                vec = (w >> 26) & 1
                size = (4 << (w >> 30 & 3)) if vec else 8 if w >> 31 else 4
                mode = w >> 23 & 3
                delta = size * signed(w >> 15 & 127, 7)
                require(mode in (1, 2, 3) and (mode == 2 or n == 31), "invalid paired update")
                p = plus(base(), delta if mode != 1 else 0)
                if mode == 3:
                    self.sp += delta
                for j, y in enumerate((d, w >> 10 & 31)):
                    q = plus(p, j * size)
                    y += 32 if vec else 0
                    if w >> 22 & 1:
                        r[y] = self.io(q, size)
                    else:
                        self.io(q, size, r[y])
                if mode == 1:
                    self.sp += delta
            elif w & 0xFFC00000 in (0x91000000, 0xD1000000):
                v = plus(base(), (-1 if w >> 30 & 1 else 1) * (w >> 10 & 4095))
                if d == 31:
                    require(
                        isinstance(v, Ptr) and v.region == "stack" and v.offset <= 0 and v.offset % 16 == 0,
                        "invalid SP",
                    )
                    self.sp = v.offset
                else:
                    r[d] = v
            elif w & 0x9F000000 == 0x90000000:
                r[d] = ((addr + 4 * pc) & ~4095) + 4096 * signed((w >> 5 & 0x7FFFF) << 2 | (w >> 29 & 3), 21)
            elif w & 0x3B000000 in (0x39000000, 0x38000000):
                vec = w >> 26 & 1
                size = 1 << ((w >> 30 & 3) + (4 if vec and w >> 23 & 1 else 0))
                y = d + (32 if vec else 0)
                load = (w >> 22) & 1
                mode = 0
                delta = 0
                p = base()
                if w & 0x3B000000 == 0x39000000:
                    p = plus(p, size * (w >> 10 & 4095))
                elif w >> 21 & 1:
                    require(w >> 13 & 7 == 3 and w >> 10 & 3 == 2, "unexpected register offset")
                    p = plus(p, scalar(r[m]) * (size if w >> 12 & 1 else 1))
                else:
                    delta = signed(w >> 12 & 511, 9)
                    mode = w >> 10 & 3
                    require(mode in (0, 1, 3), "unsupported addr mode")
                    if mode != 1:
                        p = plus(p, delta)
                if load:
                    r[y] = self.io(p, size)
                else:
                    self.io(p, size, r[y])
                if mode in (1, 3):
                    r[n] = plus(base(), delta)
            elif w & 0xFFE0FFE0 == 0xAA0003E0:
                r[d] = r[m]
            elif w & 0xFF800000 in (0x52800000, 0xD2800000):
                r[d] = (w >> 5 & 65535) << (16 * (w >> 21 & 3))
            elif w == 0x6F00E400:
                r[32] = 0
            elif w & 0x7FC0001F == 0x7100001F:
                self.compare(r[n], w >> 10 & 4095)
            elif w & 0x7FE0FC1F == 0x6B00001F:
                self.compare(r[n], r[m])
            elif w & 0xFFE00000 == 0x8B000000:
                amount = w >> 10 & 63
                r[d] = plus(r[n], (scalar(r[m]) << amount) % 2**64)
            elif w & 0xFFC00000 == 0xF1000000:
                a = scalar(r[n])
                b = w >> 10 & 4095
                self.compare(a, b)
                r[d] = (a - b) % 2**64
            elif w & 0x3FFFFC00 in (0x1AC00C00, 0x1AC00800):
                size = {0xDAC00C00: 64, 0x5AC00800: 32}[w & 0xFFFFFC00]
                r[d] = reverse(r[n], size)
            elif w & 0xFFC00000 == 0xD3400000:
                rot, imms = w >> 16 & 63, w >> 10 & 63
                if imms == 63:
                    r[d] = shift(r[n], rot, 64, False)
                else:
                    require(rot == imms + 1, "unsupported UBFM")
                    r[d] = shift(r[n], 64 - rot, 64, True)
            elif w & 0xFFE00000 == 0x93C00000:
                k = w >> 10 & 63
                r[d] = pack((bits(r[m], 64) + bits(r[n], 64))[k : k + 64])
            elif w & 0xFFC00000 in (0x92400000, 0xD2400000):
                rot, imms = w >> 16 & 63, w >> 10 & 63
                require(imms < 63, "reserved bitmask")
                mask = (1 << (imms + 1)) - 1
                mask = ((mask >> rot) | (mask << (64 - rot))) % 2**64
                if w & 0x40000000:
                    r[d] = scalar(r[n]) ^ mask
                else:
                    r[d] = pack(tuple(b if mask >> j & 1 else 0 for j, b in enumerate(bits(r[n], 64))))
            else:
                next_pc = self.special(w, pc, r)
                if next_pc is not None:
                    pc = next_pc
                    continue
            pc += 1
        raise ValueError("unclosed SHA wrapper loop")
