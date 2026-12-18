"""Small exhaustive controls for the adaptive audit, independent of the archives."""
from functools import reduce
from itertools import product
from operator import add
import unittest

import z3 as z

if __package__:
    from .adaptive_circuit import Circuit, check_sum
    from .adaptive_cpu import Address, CPU, SP, bv
else:
    from adaptive_circuit import Circuit, check_sum
    from adaptive_cpu import Address, CPU, SP, bv


class Circuits(unittest.TestCase):
    def test_gate_clauses(self):
        # Check both directions of the gate relation, including negated inputs.
        for xor, sa, sb in product((False, True), (-1, 1), (-1, 1)):
            c = Circuit()
            a, b = sa*c.fresh(), sb*c.fresh()
            out = c.gate(a, b, xor)
            for u, v, w in product((False, True), repeat=3):
                facts = {1, a if u else -a, b if v else -b, out if w else -out}
                accepted = all(facts.intersection(clause) for clause in c.clauses)
                self.assertEqual(accepted, w == (u != v if xor else u and v))

    def test_words(self):
        # Exercise carry, borrow, signed literals, constants, packing and
        # comparisons over all 256 pairs. Use integer operations as the oracle.
        c = Circuit()
        x, y = z.BitVecs("x y", 4)
        xb, yb = c.word(x), c.word(y)
        outputs = [c.word(expr) for expr in (
            x + y, x - y, x & y, x | y, ~x, z.LShR(x, 3), z.LShR(x, 4),
            z.ZeroExt(2, x), z.Extract(5, 2, z.Concat(x, y)),
            x == y, x != y, z.ULT(x, y), z.ULE(x, y), z.UGT(x, y), z.UGE(x, y),
            z.If(z.ULT(x, y), y, x), z.And(x == 0, y == 0), z.Or(x == 0, y == 0),
            z.Implies(x == 0, y == 0), z.Not(x == 0),
        )]
        for i, j in product(range(16), repeat=2):
            facts = {1}
            for xs, value in ((xb, i), (yb, j)):
                for k, bit in enumerate(xs):
                    facts.add(bit if value & (1 << k) else -bit)
            for (a, b, xor), gate in c.gates.items():
                u, v = a in facts, b in facts
                result = (u != v) if xor else u and v
                facts.add(gate if result else -gate)
            self.assertEqual(len(facts), c.count)
            self.assertTrue(all(facts.intersection(clause) for clause in c.clauses))
            got = [sum(1 << k for k, lit in enumerate(bits) if lit in facts) for bits in outputs]
            self.assertEqual(got, [
                (i+j) & 15, (i-j) & 15, i & j, i | j, 15-i, i >> 3, 0,
                i, ((16*i+j) >> 2) & 15, i == j, i != j, i < j, i <= j, i > j, i >= j,
                max(i, j), i == j == 0, i == 0 or j == 0, i != 0 or j == 0, i != 0,
            ])

    def test_unsupported(self):
        x = z.BitVec("x", 64)
        with self.assertRaisesRegex(ValueError, "unsupported operation"):
            Circuit().word(x * x)

    def test_selector(self):
        kinds = [z.BitVec(f"k{i}", 8) for i in range(257)]
        bits = [z.If(a == b, bv(0), bv(1)) for a, b in zip(kinds, kinds[1:])]
        check_sum(reduce(add, reversed(bits)), kinds)
        for replacement in (bits[1], bv(0), bits[0] + bv(1), bits[0] + bv(1 << 63)):
            with self.assertRaisesRegex(ValueError, "different vector count"):
                check_sum(reduce(add, [replacement, *bits[1:]]), kinds)


class Decoder(unittest.TestCase):
    def setUp(self):
        self.cpu = CPU([bv(1)]*8, [bv(0)]*12, [], None, 544)

    def test_branch_is_not_return(self):
        self.assertEqual(self.cpu.step(7, 0xd65f03c0), (True, -1))
        self.assertEqual(self.cpu.step(7, 0x17fffff9), (True, 0))
        with self.assertRaisesRegex(ValueError, "branch before function"):
            self.cpu.step(7, 0x17fffff8)

    def test_stack_lifetime(self):
        self.cpu.adjust(-16)
        self.cpu.slot(SP, 0, bv(7))
        with self.assertRaisesRegex(ValueError, "caller stack overwrite"):
            self.cpu.slot(SP, 16, bv(1))
        self.cpu.adjust(16)
        self.cpu.adjust(-16)
        with self.assertRaisesRegex(ValueError, "uninitialized"):
            self.cpu.slot(SP, 0)

    def test_bad_memory(self):
        with self.assertRaisesRegex(ValueError, "descriptor overread"):
            self.cpu.slot(Address("desc", 0), 16)
        with self.assertRaisesRegex(ValueError, "invalid ledger access"):
            self.cpu.slot(Address("totals"), 96, bv(9))
        with self.assertRaisesRegex(ValueError, "unexpected selector range"):
            self.cpu.transfer(True, "q", 2, Address("data", 0), 242)


if __name__ == "__main__":
    unittest.main()
