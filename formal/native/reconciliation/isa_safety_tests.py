"""Small, archive-independent checks of the access and coverage proofs."""
from importlib.util import find_spec
import struct
import unittest

OPTIONAL = all(find_spec(name) is not None for name in ("unicorn", "capstone", "z3"))
if OPTIONAL:
    if __package__:
        from . import isa_safety as audit
    else:
        import isa_safety as audit
    mem = audit.mem
    z = mem.z


@unittest.skipUnless(OPTIONAL, "requires the optional Unicorn, Capstone and Z3 environment")
class MemoryChecks(unittest.TestCase):
    def test_partial_overwrite_and_gap(self):
        s = mem.State({}, {}, ())
        s.write(-16, mem.const(0x12345678))
        s.write(-14, mem.const(0xab, 8))
        self.assertEqual(s.read(-16, 8).as_long(), 0x12ab5678)
        with self.assertRaisesRegex(ValueError, "uninitialized byte"):
            s.read(-12, 8)

    def test_released_stack_is_not_readable_after_reallocation(self):
        ops = mem.decode(struct.pack("<II", 0x910603ff, 0xd10603ff), mem.BATCH)
        check = mem.Analysis(ops)
        s = mem.cut(84)
        self.assertIn(-184, s.memory)
        for check.pc, op in enumerate(ops):
            check.step(s, op)
        with self.assertRaisesRegex(ValueError, "uninitialized byte"):
            s.read(-184, 8)

    def test_progress_requires_a_branch_fact(self):
        for head in mem.HEADS:
            check = mem.Analysis([])
            check.pc = head
            s = mem.cut(head)
            with self.assertRaisesRegex(ValueError, "loop range or progress"):
                check.edge(s, head, head)
            s.regs["x8"] += 1
            with self.assertRaisesRegex(ValueError, "loop range or progress"):
                check.edge(s, head, head)
            check.edge(s.fork(s.regs["x8"] != mem.N), head, head)

    def test_private_spill_cannot_become_an_accumulator(self):
        s = mem.cut(84)
        s.write(-176, mem.SAVED["x21"])
        with self.assertRaisesRegex(ValueError, "private state"):
            mem.Analysis([]).edge(s, 84, 84)

    def test_contradiction_cannot_establish_loop_progress(self):
        s = mem.cut(84).fork(mem.INDEX == mem.N)
        check = mem.Analysis([])
        check.pc = 84
        with self.assertRaisesRegex(ValueError, "inconsistent loop"):
            check.edge(s, 84, 84)

    def test_uninitialized_source_register(self):
        check = mem.Analysis([])
        check.pc = 85
        op, = mem.decode(struct.pack("<I", 0xf8687a99), mem.BATCH + 85*4)
        s = mem.cut(84)
        del s.regs["x20"]
        with self.assertRaisesRegex(ValueError, "dead state"):
            check.step(s, op)

    def test_invalid_shape_must_return_seven_without_publication(self):
        check = mem.Analysis([])
        check.pc = 988
        s = mem.interface().fork(z.Not(mem.VALID))
        s.regs.update(x0=mem.const(0), x1=mem.const(7))
        check.finish(s, 0, mem.SAVED["x30"])
        s.regs["x1"] = mem.const(0)
        with self.assertRaisesRegex(ValueError, "publication on wrong shape"):
            check.finish(s, 0, mem.SAVED["x30"])
        s.written = 8
        with self.assertRaisesRegex(ValueError, "partial ledger"):
            check.finish(s, 0, mem.SAVED["x30"])

    def test_selector_address_limit(self):
        # LDUR Q5,[X13,#241] touches byte 256. Shifting by one overreads.
        s = mem.cut(761).fork(z.UGE(mem.N, 1024))
        check = mem.Analysis([])
        check.pc = 640
        good, bad = mem.decode(struct.pack("<II", 0x3ccf11a5, 0x3ccf21a5), mem.BATCH)
        check.step(s, good)
        with self.assertRaisesRegex(ValueError, "selector window"):
            check.step(s, bad)

    def test_address_spans_have_nonempty_premises(self):
        self.assertEqual(len(audit.spans()), 8)


if __name__ == "__main__":
    unittest.main()
