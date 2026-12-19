"""Synthetic tests of the grouped instruction checker. No executable files."""
from importlib.util import find_spec
import unittest

AVAILABLE = all(find_spec(name) for name in ("capstone", "pypcode", "unicorn", "z3"))
if AVAILABLE:
    if __package__:
        from . import vector_commit as commit, vector_isa as isa, vector_execution as execution
    else:
        import vector_commit as commit
        import vector_isa as isa
        import vector_execution as execution
    import z3 as z


@unittest.skipUnless(AVAILABLE, "requires external architecture tools")
class Grouped(unittest.TestCase):
    def test_unsigned_byte_sum(self):
        state = isa.State
        value = isa.const(-1)
        self.assertEqual(z.simplify(sum(isa.resize(isa.lane(value, j, 8), 16)
                                        for j in range(8))).as_long(), 2040)
        with self.assertRaisesRegex(ValueError, "unexpected byte reduction"):
            state.user_op([self.InvalidHelper()], [value, isa.const(2)])

    class InvalidHelper:
        def getUserDefinedOpName(self):
            return "NEON_uaddlv"

    def test_vset(self):
        model = isa.Model()
        for index, word in ((258, 0x2e611c59), (260, 0x2e631c93), (278, 0x2e3038a5)):
            raw = word.to_bytes(4, "little")
            effect, = isa.decode({"word": (0x1000+4*index, raw)})["word"]
            with self.assertRaises(isa.spec.Difference):
                isa.sl.compare(model, raw, effect, state=isa.State)
            pending = []
            isa.compare(model, "batch", index, effect, pending)
            self.assertEqual(len(pending), 1)
            changed = (word ^ (1 << 5)).to_bytes(4, "little")
            with self.assertRaises(isa.spec.Difference):
                isa.sl.compare(model, changed, effect, state=isa.VSet)

    def test_bit_product(self):
        for x, y in ((0, 1), (3, -1), (1 << 63, 2), (0x4567, 0x1234), (-1, -1)):
            outputs = isa.Circuit().word(isa.const(x)*isa.const(y))
            self.assertTrue(set(outputs) <= {-1, 1})
            self.assertEqual(sum(1 << j for j, bit in enumerate(outputs) if bit == 1),
                             (x*y) % (1 << 64))

    def test_quotient_bits(self):
        c = isa.Circuit()
        x, y = z.BitVecs("x y", 64)
        a = c.word(z.UDiv(x, y))
        self.assertEqual(a, c.word(z.UDiv(z.Extract(63, 0, x), y)))
        self.assertNotEqual(a, c.word(z.UDiv(y, x)))

    def test_wrong_ledger_slot(self):
        state = commit.State({}, 0)
        state.reg["x20"] = state.reg["x26"] = state.i+256
        state.group_layout(state.i, state.old, entering=True)
        state.mem[0x58], state.mem[0x60] = state.mem[0x60], state.mem[0x58]
        with self.assertRaisesRegex(ValueError, "reduction layout failed .sat"):
            state.group_layout(state.i, state.old, entering=True)

    def test_all_statuses(self):
        statuses = set()
        for rows, start, mismatch in execution.cases():
            lengths = [len(rows)+int(j == mismatch) for j in range(8)]
            accepted, code, ledger = execution.reference(rows, start, lengths)
            statuses.add(code)
            if code != 7:
                self.assertEqual((accepted, 0, ledger), execution.reference(
                    rows[:accepted], start, [accepted]*8))
            else:
                self.assertEqual((accepted, ledger), (0, execution.serialize(start)))
        self.assertEqual(statuses, set(range(8)))


if __name__ == "__main__":
    unittest.main()
