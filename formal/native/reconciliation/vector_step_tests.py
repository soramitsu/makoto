"""Controls run on the exact linked fragment without executing a benchmark."""
from importlib.util import find_spec
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

OPTIONAL = all(find_spec(name) is not None for name in ("capstone", "z3"))
if OPTIONAL:
    if __package__:
        from . import vector_step as vs
    else:
        import vector_step as vs


# Public record_batch words 72..279 shared by the chain and slices links.
FRAGMENT = bytes.fromhex("""
20e4000fe88740f9e8ab05a9e1e4000fe2e5000f83e4000f64e5000f11208052e8ab4ea9eaa706a9e84f00f911e4006f
fa0311aa12e4006f07e4006f10e4006f14e4006f16e4006f15e4006f17e4006f05e4006f06e4006f18e4006fdf0211eb
e2150054fc2b00f93b0040f9e82340f91c0140f9680040f9490040f9aa0040f98c0040f9cd0040f9ef0040f99e810091
59c1009129c100910ec10091ef810091ac810091f40316aa736b74fc79a6082f3aa7102f2d03188bbbf17ead7d8ffb4e
8801188b1e7d7fadde1f3b6ed001188bf101188b08a67ead2a2e7fad4a1d286ede1faa4e3501188baab27ead4d85e86e
0a35ea6e581db84eca03188b4a397fad4d1d2d6e181fad4e6d9be04ede1faa4ede1f6d4ebd13ba2e181fbd4e7187f14e
7b37f16e5286fb6e1b1d6d4e6787e74e7b37e76e1086fb6ebb1d284e7d87f54e7537fd6efb86f56e4885f44e5435e86e
ca86f46e948ffc4e8d9be04ef51f3c6e761d296eb51eb64eb51eae4e9685e96ed61d366e3735ec6ef61eb64eb51e6d4e
9412ba6ed61fb64e1a1fb44ed81eb54e9487f14e9137f46e5586f16e311d6d4e3686e74e2736f66e1786e76eb01d294e
0786fd4e1036e76e7087f06ed185e84ed235f16e5285f26ebbf17fad1d7940adbd1f3b6e1fa27fad292a40ad291d3f6e
bd1fa94ea9ae7fad2c85ff6e4d3940adac1d2c6ee937e96e291dac4e39a7106f5a1fa94e698ffb4e2911b92e181fa94e
699be04ebd1fad4ebd1f694e5a1fbd4e7487f44e7b37f46eb586fb6efb1f694e7687f64e7b37f66ef786fb6e9b6b74fc
3d1d3f4ebf87e74ea737ff6e1d86e76ea985f14ea735e96e4c86e76e878ffc4e8d9be04ed01f3c6e511d286e101eb14e
101eae4e7185e86ed11d316e1235eb6e511eb14e101e6d4ee710b96e111fb14e471fa74e301eb04ef81cb04e9187f44e
8737f16eb286e76e101d6d4e0786f64e1036e76ef086f06eb41d284e9586ff4e9436f56eb787f46ed485e94ed635f46e
9685f66e6586250e94220091738e202ede030191791eb30e591c612e39030191931c632e29010191ce010191391f3b0e
ef010191331f332e8c010191661ea60e9f021aeba3ecff54fc2b40f9c6a8302ec800261e06ab306ec93c010e0801092a
1f1d0072610b0054a538302ea900261e
""")


@unittest.skipUnless(OPTIONAL, "requires Capstone and Z3")
class StepTests(unittest.TestCase):
    def test_linked_words(self):
        self.assertEqual(vs.sha256(FRAGMENT).hexdigest(), vs.STEP_SHA)
        self.assertEqual(vs.sha256(FRAGMENT[4*42:4*198]).hexdigest(), vs.INNER_SHA)
        self.assertEqual(vs.sha256(vs.HEADER.read_bytes()).hexdigest(), vs.SOURCE_SHA)
        result = vs._replay(FRAGMENT)
        self.assertEqual(result, dict(words=208, inner_words=156, group_rows=256,
                                      step_rows=8, iterations=32, step_loads=14,
                                      step_register_reads=26, step_bytes=400, accumulators=11))

    def test_mutations_below_digest_gate(self):
        rejected = vs.controls(FRAGMENT)
        self.assertEqual(len(rejected), 13)
        self.assertEqual(sum(reason.endswith(" sat") for reason in rejected.values()), 8)

    def test_fail_closed(self):
        for bad in (FRAGMENT[:-1], FRAGMENT+b"\0"*4, b"\xff"*4 + FRAGMENT[4:],
                    bytes.fromhex("1f2003d5") + FRAGMENT[4:]):  # NOP
            with self.subTest(prefix=bad[:4], size=len(bad)), self.assertRaises(ValueError):
                vs._replay(bad)
        with patch.object(vs.z, "SolverFor") as solver:
            solver.return_value.check.return_value = vs.z.unknown
            with self.assertRaisesRegex(ValueError, "unknown"):
                vs._replay(FRAGMENT)

    def test_group_handoff(self):
        z = vs.z
        inputs = ([vs._bv(10+j) for j in range(8)], [vs._bv(20+j) for j in range(12)],
                  vs._bv(256), vs._bv(42))
        regs, slots = vs._initial(*inputs)
        self.assertTrue(z.is_true(z.simplify(vs.entry72(regs, slots, *inputs))))
        for bank in (regs, slots):
            for key in bank:
                bank[key] += 1
                self.assertTrue(z.is_false(z.simplify(vs.entry72(regs, slots, *inputs))))
                bank[key] -= 1

    def test_guarded_inputs(self):
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / "measure"
            file.write_bytes(FRAGMENT)
            with self.assertRaisesRegex(ValueError, "unknown vector driver"):
                vs.audit(file, "other")
            with patch.object(vs, "HEADER", file), self.assertRaisesRegex(ValueError, "source"):
                vs.audit(file, "chain")
            file.write_bytes(bytes(0x100001))
            with self.assertRaisesRegex(ValueError, "invalid vector image"):
                vs.audit(file, "slices")


if __name__ == "__main__":
    unittest.main()

