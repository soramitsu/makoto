"""Little-endian bit circuits for the batch formulas and SIMD selector.

Literal 1 is fixed true. Only syntactic Z3 operations are used here.
"""
from collections import Counter

import z3 as z

if __package__:
    from .adaptive_cpu import require
else:
    from adaptive_cpu import require


class Circuit:
    def __init__(self):
        self.count = 1
        self.clauses = [(1,)]
        self.gates = {}
        self.nodes = {}

    def fresh(self):
        self.count += 1
        return self.count

    def gate(self, a, b, xor=False):
        if a == b:
            return -1 if xor else a
        if a == -b:
            return 1 if xor else -1
        if abs(a) > abs(b):
            a, b = b, a
        if abs(a) == 1:
            return (-a*b if xor else (b if a == 1 else -1))
        key = (a, b, xor)
        if key not in self.gates:
            c = self.fresh()
            if xor:
                self.clauses.extend(((a, b, -c), (-a, -b, -c), (a, -b, c), (-a, b, c)))
            else:
                self.clauses.extend(((a, -c), (b, -c), (-a, -b, c)))
            self.gates[key] = c
        return self.gates[key]

    def both(self, bits):
        acc = 1
        for b in bits:
            acc = self.gate(acc, b)
        return acc

    def mux(self, test, yes, no):
        if yes == no:
            return yes
        return -self.gate(-self.gate(test, yes), -self.gate(-test, no))

    def word(self, expr):
        node = expr.get_id()
        if node not in self.nodes:
            width = 1 if z.is_bool(expr) else expr.size()
            bits = self.translate(expr, width)
            require(len(bits) == width, "unexpected bit-vector width")
            # Retain the AST. IDs may be reused after a temporary term dies.
            self.nodes[node] = expr, bits
        return self.nodes[node][1]

    def translate(self, expr, width):
        if z.is_true(expr):
            return (1,)
        if z.is_false(expr):
            return (-1,)
        if z.is_bv_value(expr):
            n = expr.as_long()
            return tuple(1 if n & (1 << j) else -1 for j in range(width))
        op = expr.decl().kind()
        if op == z.Z3_OP_UNINTERPRETED and z.is_const(expr):
            return tuple(self.fresh() for _ in range(width))
        args = [self.word(c) for c in expr.children()]
        if op in (z.Z3_OP_NOT, z.Z3_OP_BNOT):
            return tuple(-b for b in args[0])
        if op == z.Z3_OP_AND:
            return (self.both(x[0] for x in args),)
        if op == z.Z3_OP_OR:
            return (-self.both(-x[0] for x in args),)
        if op == z.Z3_OP_IMPLIES:
            return (-self.gate(args[0][0], -args[1][0]),)
        if op == z.Z3_OP_ITE:
            return tuple(self.mux(args[0][0], a, b) for a, b in zip(*args[1:], strict=True))
        if op == z.Z3_OP_ZERO_EXT:
            return args[0] + (-1,)*expr.params()[0]
        if op == z.Z3_OP_EXTRACT:
            hi, lo = expr.params()
            return args[0][lo:hi+1]
        if op == z.Z3_OP_CONCAT:
            return args[1] + args[0]
        if op == z.Z3_OP_BLSHR:
            shift = min(width, expr.arg(1).as_long())
            return args[0][shift:] + (-1,)*shift
        require(len(args) == 2, f"unsupported operation {op}")
        pairs = zip(*args, strict=True)
        if op in (z.Z3_OP_EQ, z.Z3_OP_DISTINCT):
            eq = self.both(-self.gate(a, b, True) for a, b in pairs)
            return (eq if op == z.Z3_OP_EQ else -eq,)
        if op == z.Z3_OP_BOR:
            return tuple(-self.gate(-a, -b) for a, b in pairs)
        if op == z.Z3_OP_BAND:
            return tuple(self.gate(a, b) for a, b in pairs)
        if op in (z.Z3_OP_UGEQ, z.Z3_OP_UGT, z.Z3_OP_ULEQ, z.Z3_OP_ULT):
            flag = 1 if op in (z.Z3_OP_ULEQ, z.Z3_OP_UGEQ) else -1
            for a, b in pairs:
                # The most significant difference seen so far wins.
                flag = self.mux(self.gate(a, b, True), a if op in (z.Z3_OP_UGEQ, z.Z3_OP_UGT) else b, flag)
            return (flag,)
        if op in (z.Z3_OP_BADD, z.Z3_OP_BSUB):
            minus = op == z.Z3_OP_BSUB
            carry, out = (1 if minus else -1), []
            for a, b in pairs:
                b = -b if minus else b
                parity = self.gate(a, b, True)
                out.append(self.gate(parity, carry, True))
                carry = self.mux(parity, carry, a)
            return tuple(out)
        raise ValueError(f"unsupported operation {op}")

    def dimacs(self, expr):
        require(z.is_bool(expr), "need a proposition")
        (bad,) = self.word(expr)
        self.clauses.append((bad,))
        lines = [f"p cnf {self.count} {len(self.clauses)}"]
        lines.extend(" ".join(map(str, c)) + " 0" for c in self.clauses)
        return ("\n".join(lines) + "\n").encode("ascii")


def terms(circuit, x, offset=0):
    """Flatten complete 64-bit sums through register packing and spill slots.

    A partial add cannot be reassociated. At any other boundary, reduce the
    actual bits including all masks, shifts, extensions and comparisons.
    """
    require(0 <= offset <= x.size()-64, "selector slice out of bounds")
    op = x.decl().kind()
    if op == z.Z3_OP_EXTRACT:
        yield from terms(circuit, x.arg(0), offset + x.params()[1])
    elif op == z.Z3_OP_CONCAT and x.num_args() == 2:
        width = x.arg(1).size()
        require(offset >= width or offset + 64 <= width, "split selector lane")
        if offset >= width:
            yield from terms(circuit, x.arg(0), offset-width)
        else:
            yield from terms(circuit, x.arg(1), offset)
    elif op == z.Z3_OP_BOR and x.num_args() == 2 and z.eq(x.arg(0), x.arg(1)):
        yield from terms(circuit, x.arg(0), offset)
    elif op == z.Z3_OP_BADD and x.size() == 64:
        for part in x.children():
            yield from terms(circuit, part)
    else:
        yield circuit.word(x)[offset:offset+64]


def check_sum(result, kinds):
    """Compare multisets of bit circuits in the same namespace of input bits.

    A permutation of 64-bit addends preserves their sum modulo 2^64. All
    256 expected addends have zero upper bits, so their sum is also exact.
    """
    require(result.size() == 64 and len(kinds) == 257, "selector width")
    circuit = Circuit()
    expected = Counter(circuit.word(z.If(a == b, z.BitVecVal(0, 64), z.BitVecVal(1, 64)))
                       for a, b in zip(kinds, kinds[1:]))
    require(Counter(terms(circuit, result)) == expected, "different vector count")


def circuit_observations():
    """Export the real Z3 translation, before evaluating any bits or clauses."""
    relations = []
    for xor in (False, True):
        for sa in (-1, 1):
            for sb in (-1, 1):
                c = Circuit()
                a, b = sa * c.fresh(), sb * c.fresh()
                relations.append([a, b, xor, c.gate(a, b, xor), c.clauses])
    c = Circuit()
    x, y = z.BitVecs("x y", 4)
    inputs = c.word(x), c.word(y)
    outputs = [c.word(expr) for expr in (
        x + y, x - y, x & y, x | y, ~x, z.LShR(x, 3), z.LShR(x, 4),
        z.ZeroExt(2, x), z.Extract(5, 2, z.Concat(x, y)),
        x == y, x != y, z.ULT(x, y), z.ULE(x, y), z.UGT(x, y), z.UGE(x, y),
        z.If(z.ULT(x, y), y, x), z.And(x == 0, y == 0), z.Or(x == 0, y == 0),
        z.Implies(x == 0, y == 0), z.Not(x == 0),
    )]
    return dict(relations=relations, count=c.count, inputs=inputs, outputs=outputs,
                gates=[(*key, gate) for key, gate in c.gates.items()], clauses=c.clauses)


def observe(commands):
    """Run native requests against the independent symbolic readers."""
    from functools import reduce
    from operator import add

    if __package__:
        from .adaptive_cpu import Address, CPU, bv
    else:
        from adaptive_cpu import Address, CPU, bv

    def concrete(test):
        if isinstance(test, bool):
            return test
        value = z.simplify(test)
        require(z.is_true(value) or z.is_false(value), "unresolved observation")
        return z.is_true(value)

    kinds = [z.BitVec(f"k{i}", 8) for i in range(257)]
    bits = [z.If(a == b, bv(0), bv(1)) for a, b in zip(kinds, kinds[1:])]
    for name, *args in commands:
        try:
            if name == "init":
                cpu = CPU([bv(1)] * 8, [bv(0)] * 12, [], None, 544)
                cpu.write(8, bv(1 << 32))
                cpu.zero, cpu.carry = z.BoolVal(False), z.BoolVal(True)
                yield None
            elif name == "step":
                branch = cpu.step(*args)
                yield None if branch is None else (concrete(branch[0]), branch[1])
            elif name == "adjust":
                yield cpu.adjust(*args)
            elif name == "sp":
                yield cpu.sp
            elif name == "slot":
                space, offset, *data = args
                yield z.simplify(cpu.slot(Address(space), offset, *map(bv, data))).as_long()
            elif name == "transfer":
                yield cpu.transfer(True, "q", args[0], Address("data"), args[1])
            elif name == "write":
                yield cpu.write(args[0], bv(args[1]))
            elif name == "inspect":
                yield z.simplify(cpu.read(*args)).as_long(), concrete(cpu.zero), concrete(cpu.carry), cpu.sp
            elif name == "unsupported":
                x = z.BitVec("x", 64)
                yield Circuit().word(x * x)
            elif name == "selector":
                mode, value = args
                terms = bits.copy()
                if mode == "reverse":
                    terms.reverse()
                elif mode == "repeat":
                    terms[0] = bits[value]
                elif mode == "literal":
                    terms[0] = bv(value)
                elif mode == "add":
                    terms[0] += bv(value)
                else:
                    raise ValueError("unknown selector edit")
                yield check_sum(reduce(add, terms), kinds)
            else:
                raise ValueError("unknown adaptive check")
        except ValueError as exc:
            yield str(exc).removesuffix(f" {z.Z3_OP_BMUL}")


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from core_binding import encoded, run_checker

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", required=True,
                        help="check the symbolic CPU, selector and four-bit circuit")
    parser.parse_args()
    package = "reconciliation/adaptive_checks"
    program = json.loads(run_checker(package, ["requests"], []))
    inputs = [encoded(list(observe(program))), encoded(circuit_observations())]
    print(run_checker(package, ["check"], inputs).decode())
