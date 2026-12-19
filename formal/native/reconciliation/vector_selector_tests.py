"""Small regressions for the exact suffix selector contract."""
from importlib.util import find_spec
import unittest

OPTIONAL = all(find_spec(name) is not None for name in ("capstone", "z3", "unicorn"))
if OPTIONAL:
    if __package__:
        from . import vector_selector as vs
    else:
        import vector_selector as vs


@unittest.skipUnless(OPTIONAL, "requires Capstone, Z3 and Unicorn")
class SelectorTests(unittest.TestCase):
    def test_thresholds(self):
        for length, changes, mixed in ((1023, 256, False), (1024, 95, False),
                                       (1024, 96, True), (65535, 256, True)):
            cond = vs.mem.evaluate(vs.MIXED, [(vs.scalar.N, vs.mem.const(length)),
                                              (vs.SAMPLE, vs.mem.const(changes))])
            self.assertTrue(vs.z.is_true(cond) if mixed else vs.z.is_false(cond))

    def test_each_pair_exactly_once(self):
        kinds = [vs.mem.fresh(8) for _ in range(257)]
        terms = [vs.z.If(a == b, vs.mem.const(0), vs.mem.const(1))
                 for a, b in zip(kinds, kinds[1:])]
        vs.paths.selector(sum(reversed(terms)), kinds)
        with self.assertRaisesRegex(ValueError, "missing selector term"):
            vs.paths.selector(sum(terms[:-1]), kinds)
        with self.assertRaisesRegex(ValueError, "duplicate selector term"):
            vs.paths.selector(sum(terms[:-1]) + terms[0], kinds)


if __name__ == "__main__":
    unittest.main()
