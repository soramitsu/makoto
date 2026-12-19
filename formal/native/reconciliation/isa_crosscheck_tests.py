"""Exercise the independent step checker without a retained release."""
from importlib.util import find_spec
from pathlib import Path
import struct
from tempfile import TemporaryDirectory
import unittest

OPTIONAL = all(find_spec(name) is not None for name in ("unicorn", "capstone", "z3"))
if OPTIONAL:
    if __package__:
        from . import isa_crosscheck as check, isa_crosscheck_paths as paths
    else:
        import isa_crosscheck as check
        import isa_crosscheck_paths as paths


@unittest.skipUnless(OPTIONAL, "requires the optional Unicorn, Capstone and Z3 environment")
class IsaControls(unittest.TestCase):
    def test_no_partial_inputs(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "measure"
            for body in (b"", b"\xff" * 0x84001):
                path.write_bytes(body)
                with self.assertRaisesRegex(ValueError, "chain image"):
                    check.image(path)
        with self.assertRaisesRegex(ValueError, "partial disassembly"):
            check.decode(b"\x00\x00\x00", check.BASE)

    def test_single_step_and_corruption(self):
        # A W operand treats 2^32 as zero. Its X counterpart takes the branch.
        addr = check.BASE + check.REGIONS["batch"][0]
        w = struct.pack("<I", 0x350068d1)
        x = struct.pack("<I", 0xb50068d1)
        effect, = check.decode(w, addr)
        check.SingleStep({"batch": w}).run(effect, "cbnz")
        with self.assertRaisesRegex(check.Difference, "trial 3: pc mismatch"):
            check.SingleStep({"batch": x}).run(effect, "cbnz")

    def test_symbolic_controls(self):
        sym = check.symbolic
        for position, (old, replacement, _) in check.CONTROLS.items():
            name, pc = position
            if name != "batch":
                continue
            with self.subTest(pc=pc):
                # All data are fresh symbols. Only the object locations matter.
                before = sym.proof.invariant(84, sym.proof.D, sym.proof.I)
                before.x.update({j: sym.variable(j) for j in (11, 16, 17, 25)})
                before.v.update({j: sym.variable(f"vec{j}", 128) for j in (0, 1, 2, 14, 15)})
                if pc == 24:
                    before = sym.cpu.CPU(sym.proof.LENS, sym.proof.S, sym.proof.ROW, None, 544)
                if pc == 172:
                    before.x[8] = sym.cpu.Address("data", 0)
                addr = check.BASE + check.REGIONS["batch"][0] + 4*pc
                good, = check.decode(struct.pack("<I", old), addr)
                bad, = check.decode(struct.pack("<I", replacement), addr)
                sym.equivalent(before, pc, old, good)
                with self.assertRaisesRegex(check.Difference, "symbolic effects differ"):
                    sym.equivalent(before, pc, old, bad)

    def test_extended_circuit_operations(self):
        z = check.z
        gates = paths.Circuit()
        for n in (0, 1, 0x7f, 0x80, 0xff):
            word = check.const(n, 8)
            for expr in (z.SignExt(56, word), word << 0, word << 7, word << 8, word << 12):
                bits = gates.word(expr)
                expected = z.simplify(expr).as_long()
                self.assertEqual(bits, tuple(1 if expected & (1 << j) else -1
                                             for j in range(expr.size())))
        with self.assertRaisesRegex(ValueError, "nonconstant shift"):
            gates.word(check.const(1, 8) << z.BitVec("unknown_width", 8))

    def test_changed_formula_and_empty_proof(self):
        # A complete, tiny contradiction with a valid RUP hint sequence.
        z = check.z
        with TemporaryDirectory() as folder:
            directory = Path(folder)
            cnf = directory / "problem.cnf"
            cert = directory / "refutation.lrat"
            false = z.BoolVal(False)
            cnf.write_bytes(paths.Circuit().dimacs(false))
            cert.write_text("3 0 1 2 0\n")
            self.assertEqual(len(paths.certify(false, directory, None, 1)), 2)
            with self.assertRaisesRegex(ValueError, "wrong formula"):
                paths.certify(z.BoolVal(True), directory, None, 1)
            cert.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "no empty clause"):
                paths.certify(false, directory, None, 1)

    def test_selector_terms(self):
        z = check.z
        kinds = [z.BitVec(f"byte_{i}", 8) for i in range(257)]
        terms = [z.If(a == b, check.const(0), check.const(1)) for a, b in zip(kinds, kinds[1:])]
        paths.selector(z.Sum(*terms), kinds)
        with self.assertRaisesRegex(ValueError, "missing selector"):
            paths.selector(z.Sum(*terms[:-1]), kinds)
        terms[-1] = z.If(kinds[-2] == kinds[-1], check.const(1), check.const(0))
        with self.assertRaisesRegex(ValueError, "wrong selector"):
            paths.selector(z.Sum(*terms), kinds)

    def test_unaccounted_changes_to_memory(self):
        sym = check.symbolic
        before = sym.proof.invariant(84, sym.proof.D, sym.proof.I)
        state = sym.Step(before)
        prior = state.fork()
        state.out[0] = sym.variable("unrecorded")
        with self.assertRaisesRegex(ValueError, "unexpected live memory"):
            list(state.memory_state(prior))


if __name__ == "__main__":
    unittest.main()
