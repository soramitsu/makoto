"""Scalar ABI and path regressions, including retained links when available."""
from importlib.util import find_spec
from pathlib import Path
import struct
import unittest

OPTIONAL = all(find_spec(name) is not None for name in ("capstone", "z3"))
if OPTIONAL:
    if __package__:
        from . import vector_scalar as sv
    else:
        import vector_scalar as sv

ROOT = Path(__file__).resolve().parents[3] / "target/services-02/niuepay-vector"
# Words 0..28, ending at the guard on the combined CCMP flags.
SHAPE = struct.pack("<29I", *(int(s, 16) for s in """
6db63bef 6d0133ed 6d022beb 6d0323e9 a9046ffc a90567fa
a9065ff8 a90757f6 a9084ff4 a9097bfd d10783ff a91d1be4
f900e7e2 f9415ff6 f94157ea f9414feb f94147ed f9400428
d350fd09 f100013f fa480060 fa4800a0 fa4800e0 fa4801a0
fa480160 f900d7ea fa480140 fa4802c0 54000521
""".split()))


@unittest.skipUnless(OPTIONAL, "requires Capstone and Z3")
class ScalarTests(unittest.TestCase):
    def test_entry_and_shape(self):
        sv.spans()
        state = sv.interface()
        proof = sv.Suffix([], 0)
        for pc, op in enumerate(sv.mem.decode(SHAPE, 0)):
            proof.pc = pc
            env = proof.step(state, op)
        target = sv.mem.evaluate(op.changes["pc"], env)
        proof.prove(state, target == sv.z.If(sv.mem.VALID, sv.const(29*4), sv.const(69*4)),
                    "invalid scalar guard")

    def test_loop_progress_and_pointer_provenance(self):
        proof = sv.Suffix([], 0)
        for head in sv.HEADS:
            proof.pc = head
            with self.assertRaisesRegex(ValueError, "bounds or progress"):
                proof.edge(sv.cut(head), head, head)
            s = sv.cut(head).fork(sv.z.ULT(sv.ROW+1, sv.N))
            s.regs["x0"] += 1
            proof.edge(s, head, head)
            s.write(sv.POINTERS[4]-sv.FRAME, sv.mem.COLS[6])
            with self.assertRaisesRegex(ValueError, "wrong saved slot or pointer"):
                proof.edge(s, head, head)

    def test_caller_and_saved_slots(self):
        proof = sv.Suffix([], 0)
        proof.pc = 91
        # STR X0,[SP,#640] would replace the caller's count pointer.
        for at in (480, 640):
            op, = sv.mem.decode(struct.pack("<I", 0xf90003e0 | (at//8 << 10)), 91*4)
            with self.assertRaisesRegex(ValueError, "write to caller or saved state"):
                proof.step(sv.cut(91), op)

    def test_batch_call_and_control_flow(self):
        base = 0x100010000
        raw = bytes(411*4) + struct.pack("<I", 0x94000090)
        sv.check_call(raw, base, base+4*(411+144))
        with self.assertRaisesRegex(ValueError, "scalar call or return address"):
            sv.check_call(raw, base, base+4*(411+145))
        branch, = sv.mem.decode(struct.pack("<I", 0x17ffffff), base)
        with self.assertRaisesRegex(ValueError, "scalar branch outside"):
            sv.graph([branch.ins], base)

    def test_retained_links(self):
        if not ROOT.exists():
            self.skipTest("requires the grouped archives")
        for kind in ("chain", "slices"):
            with self.subTest(kind=kind):
                r = sv.audit(ROOT/kind/"measure", kind, mutations=True)
                self.assertEqual((r["words"], r["checked"], r["unreachable"]), (1527, 1055, 472))
                self.assertEqual(len(r["mutations"]), 18)
                self.assertEqual((sum(r["paths"].values()), sum(r["feasible_paths"].values())),
                                 (55, 49))


if __name__ == "__main__":
    unittest.main()
