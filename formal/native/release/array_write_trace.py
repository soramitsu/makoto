"""Lift the live AArch64 array-writer rows, including every buffer access and conditional transfer."""

from dataclasses import dataclass

from crc64_machine import branch_target
from length_write import Val, arith, lit
from macho import require


@dataclass(frozen=True)
class Pointer:
    base: str
    offset: Val


@dataclass(frozen=True)
class Loaded:
    index: Val


def plus(a, b):
    if isinstance(a, Pointer):
        return Pointer(a.base, arith(a.offset, "+", b))
    if isinstance(b, Pointer):
        return plus(b, a)
    return arith(a, "+", b)


class Row:
    def __init__(self, ins, layout, name):
        self.ins, self.layout, self.name = ins, layout, name
        self.stride = (9, 2, 1)[layout]
        self.entry = name in ("start", "capacity", "empty", "begin")
        n = 0 if name == "empty" else 2 if name == "last" else 3
        self.p, self.i, self.n = Val(5, "p"), Val(1, "i"), Val(n, "n")
        self.cap = Val(3 if name == "start" else 5 if name == "capacity" else 90, "cap")
        self.inptr, self.outptr = Pointer("input", lit(0)), Pointer("output", lit(0))
        self.reg = {31: lit(0)}
        self.saved = {r: ("caller", r) for r in (19, 20, 21, 22)}
        self.stack = {} if self.entry else self.saved.copy()
        self.events, self.conditions, self.pcs = [], [], []
        self.flags = None
        self.reg.update(self.saved)
        if self.entry:
            self.reg.update(
                {
                    0: Pointer("out descriptor", lit(0)),
                    1: self.p,
                    2: lit(layout),
                    3: Pointer("input descriptor", lit(0)),
                }
            )
        else:
            self.reg.update(
                {
                    0: lit(1),
                    1: self.p,
                    8: self.cap,
                    9: lit(self.stride),
                    10: self.n if layout == 0 else arith(self.n, "-", self.i),
                    11: self.outptr,
                    12: self.inptr if layout == 0 else plus(self.inptr, self.i),
                    13: lit(self.stride - 1),
                    14: self.i if layout == 0 else arith(self.cap, "-", self.p),
                }
            )
            if layout == 0:
                self.reg.update({15: lit(7), 5: ("dead", 5), 19: plus(self.p, lit(1))})
        self.begin = (86, 34, 57)[layout]
        self.pc = 0 if self.entry else 59 if name == "spin" else self.begin
        if name == "spin":
            self.flags = self.p, self.cap

    def compare(self, x, rel, y):
        value = {
            "=": x.n == y.n,
            "≠": x.n != y.n,
            "<": x.n < y.n,
            "≤": x.n <= y.n,
            ">": x.n > y.n,
            "≥": x.n >= y.n,
        }[rel]
        if not (value):
            rel = {"=": "≠", "≠": "=", "<": "≥", "≤": ">", ">": "≤", "≥": "<"}[rel]
        if x.term != y.term and (not x.term.lstrip("-").isdigit() or not y.term.lstrip("-").isdigit()):
            self.conditions.append(f"{x.term} {rel} {y.term}")
        return value

    def equal(self, x, y):
        require(self.compare(x, "=", y), "incorrect register or buffer offset")

    def cond(self, cc):
        return self.compare(
            self.flags[0], {0: "=", 1: "≠", 2: "≥", 3: "<", 8: ">", 9: "≤"}[cc], self.flags[1]
        )

    def reg_offset(self, base, index):
        ptr = plus(base, index)
        require(isinstance(ptr, Pointer), "untagged memory access")
        return ptr

    def step(self):
        pc = self.pc
        w = self.ins[pc]
        x = self.reg
        self.pcs.append(pc)
        self.pc += 1
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        op = w & 0xFFE0FC00
        high = w & 0xFFC00000
        cc = w >> 12 & 15
        if w == 0xD65F03C0:
            self.pc = None
            require(
                not self.stack and all(x[r] == self.saved[r] for r in self.saved),
                "unrestored callee registers",
            )
            return
        target = branch_target(pc, w)
        if target is not None:
            if w >> 26 == 5 or (
                self.compare(x[d], "=", lit(0)) if w & 0x7E000000 == 0x34000000 else self.cond(w & 15)
            ):
                self.pc = target
            return
        if high == 0xF9400000:
            p = self.reg_offset(x[n], lit(8 * (w >> 10 & 4095)))
            require(
                p.offset.n in (0, 8) and p.base in ("out descriptor", "input descriptor"),
                "unexpected slice descriptor access",
            )
            x[d] = (
                {"out descriptor": self.cap, "input descriptor": self.n}
                if p.offset.n
                else {"out descriptor": self.outptr, "input descriptor": self.inptr}
            )[p.base]
        elif (w & 0xFF800000) in (0x52800000, 0xD2800000):
            x[d] = lit((w >> 5) & 65535)
        elif w == 0x9A891529:
            x[d] = x[n] if self.cond(cc) else plus(x[m], lit(1))  # CSINC
        elif w == 0x9A890149:
            x[d] = x[n] if self.cond(cc) else x[m]
        elif w in (0xFA489022, 0xFA488020):
            # CCMP uses immediate NZCV=2 (unsigned HI) or 0 (unsigned LO) when its condition is false.
            self.flags = (
                (x[n], x[m]) if self.cond(cc) else ((lit(1), lit(0)) if w & 15 == 2 else (lit(0), lit(1)))
            )
        elif op in (0xEB000000, 0xCB000000):
            if w >> 29 & 1:
                self.flags = (x[n], x[m])
            if d != 31:
                x[d] = arith(x[n], "-", x[m])
        elif high in (0xD1000000, 0xF1000000, 0x71000000):
            value = lit(w >> 10 & 4095)
            if w >> 29 & 1:
                self.flags = (x[n], value)
            if d != 31:
                x[d] = arith(x[n], "-", value)
        elif high == 0x91000000:
            x[d] = plus(x[n], lit(w >> 10 & 4095))
        elif op == 0x8B000000:
            # X5's speculative pointer is consumed only by the excluded vector zero-fill arm.
            x[d] = ("dead", 5) if d == 5 else plus(x[n], x[m])
        elif op == 0x9AC00800:
            require(x[m].n == self.stride and x[m].term.isdigit(), "nonconstant capacity stride")
            x[d] = Val(x[n].n // self.stride, f"({x[n].term} / {self.stride})")
        elif op == 0xAA000000 and n == 31:
            x[d] = x[m]
        elif w in (0xA9BE57F6, 0xA9014FF4):
            for r in (22, 21) if w == 0xA9BE57F6 else (20, 19):
                require(r not in self.stack, "repeated stack save")
                self.stack[r] = x[r]
        elif w in (0xA9414FF4, 0xA8C257F6):
            for r in (20, 19) if w == 0xA9414FF4 else (22, 21):
                x[r] = self.stack.pop(r)
        elif w in (0x927AE5F0, 0xB2400211, 0x927D09E2, 0x927DF1E3, 0xB2400064):
            mask = {
                0x927AE5F0: 2**64 - 64,
                0xB2400211: 1,
                0x927D09E2: 56,
                0x927DF1E3: 2**64 - 8,
                0xB2400064: 1,
            }[w]
            require(x[n].term.isdigit(), "unknown SIMD threshold")
            x[d] = lit((x[n].n | mask) if w >> 29 & 1 else (x[n].n & mask))
        elif w == 0xCB0303E7:
            x[d] = arith(lit(0), "-", x[m])
        elif w == 0x6F00E400:
            pass  # V0 is only read on the vector zero-fill path.
        elif w & 0xFFE00C00 == 0x38400400 or op == 0x38606800:
            post = w & 0xFFE00C00 == 0x38400400
            p = self.reg_offset(x[n], lit(0) if post else x[m])
            require(p.base == "input", "wrong load buffer")
            self.events.append(("load", p.offset, None))
            x[d] = Loaded(p.offset)
            if post:
                inc = w >> 12 & 511
                require(inc == 1, "wrong byte post-increment")
                x[n] = plus(x[n], lit(inc))
        elif op == 0x38206800:
            p = self.reg_offset(x[n], x[m])
            require(p.base == "output", "wrong store buffer")
            self.events.append(("store", p.offset, x[d]))
        else:
            raise ValueError(f"unsupported reachable array writer instruction {w:#010x} at +{pc * 4:#x}")

    def collect(self, mutant=False):
        while True:
            self.step()
            if (
                self.pc is None
                or self.pc == self.begin
                or (mutant and self.pcs[-1] == 59 and self.pc == 59)
            ):
                break
            require(len(self.pcs) < 100, "unexpected array writer cycle")
        x = self.reg
        if self.entry:
            if self.pc is None:
                require(not self.events, "access on empty or rejected frame")
                self.equal(x[0], lit(int(self.name == "empty")))
                self.equal(x[1], self.p if self.name == "empty" else lit(0))
            else:
                require(
                    self.name == "begin" and self.pc == self.begin and self.stack == self.saved,
                    "entry reached wrong loop or stack",
                )
                self.equal(x[0], lit(1))
                self.equal(x[1], self.p)
                self.equal(x[8], self.cap)
                self.equal(x[9], lit(self.stride))
                self.equal(x[10], self.n)
                require(x[11] == self.outptr and x[12] == self.inptr, "incorrect slice bases")
                self.equal(x[13], lit(self.stride - 1))
                self.equal(x[14], lit(0) if self.layout == 0 else arith(self.cap, "-", self.p))
                if self.layout == 0:
                    self.equal(x[15], lit(7))
        elif mutant:
            require(
                self.pc == 59 and not self.events, "mutation failed to spin before first buffer access"
            )
        else:
            cursor = plus(self.p, lit(self.stride))
            self.equal(x[1], cursor)
            if self.layout == 0:
                self.equal(x[14], plus(self.i, lit(1)))
                self.equal(x[10], self.n)
            else:
                self.equal(x[10], arith(arith(self.n, "-", self.i), "-", lit(1)))
                require(x[12].base == "input", "wrong advanced input pointer")
                self.equal(x[12].offset, plus(self.i, lit(1)))
                if self.layout == 1:
                    self.equal(x[14], arith(self.cap, "-", cursor))
            require((self.pc is None) == (self.name == "last"), "wrong final return")
            if self.pc is None:
                self.equal(x[0], lit(1))
            else:
                require(
                    self.stack == self.saved and x[11] == self.outptr,
                    "corrupt per-record stack or output base",
                )
                self.equal(x[0], lit(1))
                self.equal(x[8], self.cap)
                self.equal(x[9], lit(self.stride))
                self.equal(x[13], lit(self.stride - 1))
                if self.layout == 0:
                    require(x[12] == self.inptr, "incorrect fixed input base")
                    self.equal(x[15], lit(7))
            headers = (
                []
                if self.layout == 2
                else [("store", self.p, lit(1))]
                + [("store", plus(self.p, lit(j)), lit(0)) for j in range(1, self.stride - 1)]
            )
            expected = headers + [
                ("load", self.i, None),
                ("store", plus(self.p, lit(self.stride - 1)), Loaded(self.i)),
            ]
            require(len(self.events) == len(expected), "incorrect byte access count")
            for (kind, addr, value), (expected_kind, expected_addr, expected_value) in zip(
                self.events, expected
            ):
                require(kind == expected_kind, "incorrect byte operation")
                self.equal(addr, expected_addr)
                require(
                    self.compare(addr, "≥", lit(0))
                    and self.compare(addr, "<", self.n if kind == "load" else self.cap),
                    "access outside slice",
                )
                if isinstance(expected_value, Loaded):
                    require(isinstance(value, Loaded), "wrong stored byte")
                    self.equal(value.index, expected_value.index)
                elif expected_value is not None:
                    self.equal(value, expected_value)
        return self

    def hypothesis(self):
        s = self.stride
        return {
            "start": "cap < p",
            "capacity": f"p ≤ cap ∧ (cap-p)/{s} < n",
            "empty": "p ≤ cap ∧ n = 0",
            "begin": f"p ≤ cap ∧ 0 < n ∧ n ≤ (cap-p)/{s}",
            "last": f"0 ≤ i ∧ i+1 = n ∧ p+{s} ≤ cap",
            "more": f"0 ≤ i ∧ i+1 < n ∧ p+{s} ≤ cap",
            "enterSpin": "p < cap",
            "spin": "p < cap",
        }[self.name]

    def lemma(self, idx):
        claims = list(dict.fromkeys(self.conditions))
        ops = []
        for kind, offset, value in self.events:
            byte = "b" if kind == "load" or isinstance(value, Loaded) else value.term
            ops.append(f".{kind} ({offset.term} : Int).toNat {byte}")
        expected = "[]"
        if self.name in ("last", "more"):
            layout = ("fixed", "compact", "dense")[self.layout]
            expected = f"record .{layout} p.toNat i.toNat b"
        claims.append(f"([{', '.join(ops)}] : List Access) = {expected}")
        goal = " ∧\n    ".join(claims)
        range_rule = ",List.range_succ" if self.layout == 0 else ""
        return (
            f"def effects{idx} := ∀ (p i cap n : Int) (b : Byte), 0 ≤ p → 0 ≤ cap → 0 ≤ n → cap < 2^64 → n < 2^64 → "
            f"({self.hypothesis()}) →\n    {goal}\n"
            f"theorem proved{idx} : effects{idx} := by\n  intro p i cap n b hp hc hn hl hlen h\n  "
            f"repeat' apply And.intro\n  all_goals first | trivial | omega | (simp [record,Layout.stride{range_rule}] <;> omega)\n"
        )
