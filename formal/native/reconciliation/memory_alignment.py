"""Inspect the alignment predicates and bit/integer routes on their reached domain.

Use symbolic high address bits, both signs of the zero/nonzero test in
the generated floor-division path and all low-four-bit residues. Positive
divisors and unsigned numerators make truncating division exact here.
"""
from dataclasses import dataclass
from itertools import product
import re

if __package__:
    from . import memory_single as mem
else:
    import memory_single as mem

ms, z, ex, check = mem.ms, mem.z, mem.ex, mem.check
PRELUDE = "933e3d7529bc6a9518b6b2b346174f488a0517a3fd2383da1595ee71353c5ba2"
BOOL = ("IsAligned__1", "AllInAlignedQuantity")
PRELUDE_NAMES = ("Align_bits", "Align_int", "Slice_int", "Zeros")


def helpers(sail, model, spans):
    base = ms.read_regular(sail.parent/"v8_base.sail", 6 << 20, "missing alignment predicates")
    check(ms.digest(base) == ms.bodies.BASE_SHA256, "changed base helpers")
    prelude = ms.read_regular(sail.parent/"prelude.sail", 1 << 20, "missing prelude")
    check(ms.digest(prelude) == PRELUDE, "changed prelude")
    text = prelude.decode("ascii")
    check(text.count("overload Align = {Align_bits, Align_int}") == 1 and
          text.count("overload Slice = {slice, Slice_int}") == 1 and
          text.count("overload DIV = {ediv_nat, fdiv_int}") == 1, "wrong prelude overloads")
    pairs = {name: ms.bodies.extract(base.decode("ascii"), model, spans, "z"+name) for name in BOOL}
    for name in PRELUDE_NAMES + ("fdiv_int",):
        a, b = spans[("z"+name).encode()]
        left = None
        if name != "fdiv_int":
            defs = re.findall(r"^function "+name+r"\(.*$", text, re.M)
            check(len(defs) == 1, "missing or repeated prelude definition")
            left = defs[0]
        pairs[name] = (left, model[a:b].decode("ascii"))
    return pairs


@dataclass(frozen=True)
class Unsigned:
    x: z.BitVecRef


@dataclass(frozen=True)
class Quotient:
    x: z.BitVecRef
    divisor: int

    def __mul__(self, other):
        check(other == self.divisor, "wrong quotient multiplier")
        return Multiple(self.x, self.divisor)


@dataclass(frozen=True)
class Multiple:
    x: z.BitVecRef
    divisor: int


class Predicate(mem.Helper):
    def __init__(self, case, name, values):
        super().__init__(case, name, values)
        if not self.c and name == "Align_bits":
            self.env["n"] = self.read("x").size()

    def primitive(self, k, args):
        n = k.removeprefix("z") if self.c else k
        if n in ("Align", "Slice"):
            check(not self.c, "C overload")
            n = {"Align": "Align_bits", "Slice": "Slice_int"}[n]
        if n in PRELUDE_NAMES or n == "fdiv_int":
            return Predicate(self.case, n, args).result()
        if k in ("unsigned", "sail_unsigned"):
            a, = args
            check(z.is_bv(a) and a.size() == 64, "expected a 64-bit operand")
            return Unsigned(a)
        if k in ("gt", "lt") and isinstance(args[0], Unsigned):
            check(args[1] == 0, "unexpected sign test")
            return k == "gt" and self.case.positive
        if k in ("DIV", "tdiv_int"):
            a, d = args
            check(isinstance(a, Unsigned) and d in (1, 8, 16), "division outside reached domain")
            return Quotient(a.x, d)
        if k == "get_slice_int":
            width, value, low = args
            check(width == 64 and low == 0 and isinstance(value, Multiple),
                  "unexpected alignment slice")
            # ((x div 2^k)*2^k) in the low 64 bits, on unsigned x.
            return value.x & -(value.divisor)
        if k == "sub_bits_int":
            a, b = args
            return a-b
        if k == "eq_bits":
            a, b = args
            return a == b
        if k == "length_lbits":
            return args[0].size()
        if k == "sizeof":
            return args[0]
        if k in ("zeros", "sail_zeros"):
            count, = args
            check(count in (0, 3), "unexpected zero width")
            return count, 0
        return super().primitive(k, args)


@dataclass
class Test:
    pairs: dict
    c: bool
    positive: bool = False


def compare(pairs):
    total = 0
    for c in mem.BOOLS:
        for width in (0, 3):
            check(Predicate(Test(pairs, c), "Zeros", [width]).result() == (width, 0),
                  "wrong zero extension helper")
        for positive, width, r in product(mem.BOOLS if c else (False,), (1, 8, 16), range(16)):
            case = Test(pairs, c, positive)
            address = z.Concat(z.BitVec("upper", 60), ex.bv(r, 4))
            for name, args, expected in (
                ("IsAligned__1", (address, width), r%width == 0),
                ("AllInAlignedQuantity", (address, width, 16), r+width <= 16)):
                value = Predicate(case, name, args).result()
                check(z.is_bool(value), "missing Boolean result")
                same = z.simplify(value == expected)
                if not z.is_true(same):
                    solver = z.Solver()
                    solver.set(timeout=5000)
                    solver.add(z.Not(same))
                    check(solver.check() == z.unsat, "wrong alignment predicate "+name)
                total += 1
    return total
