"""Independent edge cases for the scalar machine-to-row correspondence."""
from importlib.util import find_spec
import unittest

OPTIONAL = all(find_spec(name) is not None for name in ("capstone", "z3"))
if OPTIONAL:
    if __package__:
        from . import vector_result as vr
    else:
        import vector_result as vr


@unittest.skipUnless(OPTIONAL, "requires Capstone and Z3")
class ResultTests(unittest.TestCase):
    def test_priority_and_overflow(self):
        row = (0, 10, 7, 3, 0, 0, 0, 4)
        paid = (1, 10, 10, 0, 7, 7, 10, 11)
        cases = [
            ((2, 10, 7, 2, 0, 0, 0, 0), (), 1),
            ((2, 10, 7, 3, 0, 0, 0, 0), (), 6),
            ((0, 10, 7, 3, 1, 0, 0, 4), (0,), 2),
            ((1, 10, 10, 0, 7, 8, 10, 11), (7,), 3),
            (row, (0, 1, 2), 4), (row, (1, 2), 5), (row, (), 0),
            (paid, (7, 8, 9), 4), (paid, (8, 9), 5), (paid, (), 0),
        ]
        code, _ = vr.equation(vr.CHECKED)
        for fields, full, want in cases:
            bindings = [(v, vr.const(n, v.size())) for v, n in zip(vr.ROW, fields, strict=True)]
            bindings += [(v, vr.const(-1 if i in full else 0)) for i, v in enumerate(vr.LIVE)]
            self.assertEqual(vr.mem.evaluate(code, bindings).as_long(), want)

    def test_success_and_failure_use_different_prefixes(self):
        proof = vr.Result([], 0)
        s = proof.initial(vr.REGULAR)
        for key, limb in vr.slots(vr.REGULAR, vr.LIVE).items():
            self.assertTrue(vr.z.eq(vr.read(s, key), limb))
        s.facts += (vr.scalar.ROW+1 == vr.scalar.N,)
        with self.assertRaises(vr.Counterexample):
            proof.equate(s, vr.REGULAR, -1, [vr.scalar.N == vr.scalar.ROW])

    def test_malformed_mixed_rows_still_count(self):
        proof = vr.Result([], 0)
        s = proof.initial(vr.MIXED)
        k = vr.ROW[0]
        with self.assertRaises(vr.Counterexample):
            proof.equate(s, vr.MIXED, vr.MIXED, [vr.z.Or(k == 0, k == 1)])

    def test_both_carries_matter(self):
        proof = vr.Result([], 0)
        s = proof.initial(vr.REGULAR)
        a, b, c = vr.LIVE[2], vr.LIVE[4], vr.LIVE[6]
        first = vr.z.If(vr.z.ULT(b+c, b), vr.const(1), vr.const(0))
        second = vr.z.If(vr.z.ULT(b+c+a, b+c), vr.const(1), vr.const(0))
        with self.assertRaises(vr.Counterexample):
            proof.equate(s, vr.REGULAR, -1, [vr.z.ULE(first+second, 1)])


if __name__ == "__main__":
    unittest.main()
