"""Small synthetic regressions for the external A64 correspondence checks."""
from importlib.util import find_spec
from pathlib import Path
import struct
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

BASE = all(find_spec(name) is not None for name in ("unicorn", "capstone", "z3"))
EXTERNAL = BASE and find_spec("pypcode") is not None
if BASE:
    import z3 as z
    if __package__:
        from . import isa_layout as layout, isa_runtime as rt, isa_sail as sail
    else:
        import isa_layout as layout
        import isa_runtime as rt
        import isa_sail as sail
if EXTERNAL:
    if __package__:
        from . import isa_sleigh as sl
    else:
        import isa_sleigh as sl


@unittest.skipUnless(BASE, "requires the A64 replay environment")
class Boundary(unittest.TestCase):
    def test_frame_and_tail(self):
        self.assertEqual(layout.OUTER_SP, 912)
        self.assertEqual(layout.OUTER_SP-layout.ADAPTER_SP+608, 816)
        self.assertEqual(layout.ROWS-15*65535, 16975)
        with self.assertRaisesRegex(ValueError, "call ranges"):
            layout.footprints(dict(caller=dict(calls=[[0, 65535]])))

    def test_overflow_and_alias(self):
        rows = [(name, 0, size, name in layout.WRITABLE)
                for name, (size, _) in layout.OBJECTS.items() if name != "image"]
        self.assertEqual(layout.addresses(rows)["separated_pairs"], 23)
        with self.assertRaisesRegex(ValueError, "out-of-range byte"):
            layout.addresses(rows+[("column1", 8_000_000, 8_000_001, False)])
        with self.assertRaisesRegex(ValueError, "read-only destination"):
            layout.addresses(rows+[("image", 0, 4, True)])

    def test_unknown_sail_source(self):
        with TemporaryDirectory() as d:
            f = Path(d)/"instrs64.sail"
            f.write_text("function clause __DecodeA64_")
            with self.assertRaisesRegex(ValueError, "wrong Sail revision"):
                sail.audit(f, {})

    def test_uncovered_encoding_bits(self):
        with self.assertRaisesRegex(ValueError, "incomplete Sail field"):
            sail.extract((0xffffffe0, 0, 6, [("Rd", "0", "4")], ["adc"]), 16)

    def test_vector_alias_and_offset(self):
        op, = rt.cross.decode(struct.pack("<I", 0x6e017800), 0x1000)
        parts = dict(Q=1, imm4=15, Rd=0, Rn=0, Rm=1)
        sail.ext(op, parts)
        with self.assertRaisesRegex(ValueError, "byte order"):
            sail.ext(op, dict(parts, imm4=14))

    def test_caller_padding_is_unreadable(self):
        op, = rt.cross.decode(struct.pack("<I", 0xf9400008), 0x1000)
        s = rt.mem.State(dict(x0=rt.STACK+104, sp=rt.STACK), {}, ())
        with self.assertRaisesRegex(ValueError, "nonprivate"):
            rt.step(s, op, -608)

    def test_same_count_different_memory_operands(self):
        # Both halves of a pair belong to one instruction. Reassigning
        # either half to a different PC, direction or width must fail.
        image = {"batch": struct.pack("<I", 0xa9000c1e)}
        two = [[0, "store", 160, 8], [0, "store", 168, 8]]
        report = dict(image_sha256="test", batch=dict(accesses=two), caller=dict(accesses=[]))
        with patch.object(rt.cross, "image", return_value=("test", image)):
            result = layout.transfer_inventory(report, None)
            self.assertEqual(result, dict(words=1, loads=0, stores=2))
            for edit in ([1, "store", 168, 8], [0, "load", 168, 8], [0, "store", 168, 4]):
                report["batch"]["accesses"] = [two[0], edit]
                with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, "memory operand"):
                    layout.transfer_inventory(report, None)


@unittest.skipUnless(EXTERNAL, "requires pypcode and the A64 replay environment")
class ExternalSteps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.model = sl.Model()

    def word(self, word):
        raw = struct.pack("<I", word)
        effect, = rt.cross.decode(raw, 0x1000)
        sl.compare(self.model, raw, effect)
        return raw, effect

    def test_nzcv_and_unrelated_register(self):
        raw, op = self.word(0xeb100331)
        flags = op.changes["nzcv"]
        for bit in range(4):
            op.changes["nzcv"] = flags ^ (1 << bit)
            with self.subTest(bit=bit), self.assertRaises(sl.Difference):
                sl.compare(self.model, raw, op)
        op.changes.update(nzcv=flags, x18=sl.const(0))
        with self.assertRaises(sl.Difference):
            sl.compare(self.model, raw, op)

    def test_two_stores_have_order(self):
        raw, op = self.word(0xa9000c1e)
        op.memory.reverse()
        with self.assertRaises(sl.Difference):
            sl.compare(self.model, raw, op)

    def test_both_conditional_outcomes(self):
        raw, op = self.word(0x54000082)
        op.changes["pc"] = sl.const(0x1004)
        with self.assertRaises(sl.Difference):
            sl.compare(self.model, raw, op)

    def test_vector_high_half_and_unmodeled_operation(self):
        raw, op = self.word(0x6f08a422)
        op.changes["q2"] ^= (1 << 127)
        with self.assertRaises(sl.Difference):
            sl.compare(self.model, raw, op)
        with self.assertRaisesRegex(ValueError, "unmodeled"):
            sl.arithmetic("UNKNOWN", [sl.const(0)]*2, 64)

    def test_flags_include_signed_overflow(self):
        for key, a, b in [("INT_SCARRY", 127, 1), ("INT_SBORROW", 128, 1)]:
            result = sl.arithmetic(key, [sl.const(a,8), sl.const(b,8)], 8)
            self.assertEqual(z.simplify(result).as_long(), 1)

    def test_circuit_integer_and_boolean_operations(self):
        circuit = sl.Circuit()
        for a in (0, 1, 23, 127, 128, 233, 255):
            for b in (0, 1, 2, 127, 128, 255):
                x, y = sl.const(a,8), sl.const(b,8)
                for expr in (x < y, x > y, z.Xor(x == 1, y == 2)):
                    want = 1 if z.is_true(z.simplify(expr)) else -1
                    self.assertEqual(circuit.word(expr), (want,))
                for expr in (x*y, z.RepeatBitVec(4, x)):
                    n = z.simplify(expr).as_long()
                    want = tuple(1 if n & (1 << i) else -1 for i in range(expr.size()))
                    self.assertEqual(circuit.word(expr), want)


if __name__ == "__main__":
    unittest.main()

