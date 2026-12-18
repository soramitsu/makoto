"""ARM64 operand and branch controls for the adaptive checker."""
import unittest

import z3 as z

if __package__:
    from .adaptive_cpu import CPU, bv
else:
    from adaptive_cpu import CPU, bv


class Decoder(unittest.TestCase):
    def setUp(self):
        self.cpu = CPU([bv(1)]*8, [bv(0)]*12, [], None, 544)
        self.cpu.write(8, bv(1 << 32))
        self.cpu.zero, self.cpu.carry = z.BoolVal(False), z.BoolVal(True)

    def test_and_wsp_rejected(self):
        # Every supported unrotated 32-bit mask, from #1 to #0x7fffffff.
        self.cpu.adjust(-16)
        for imms in range(31):
            with self.subTest(imms=imms), self.assertRaisesRegex(ValueError, "WSP"):
                self.cpu.step(0, 0x1200011f | (imms << 10))  # and wsp, w8, #mask
        self.assertEqual(self.cpu.sp, -16)

    def test_and_and_tst(self):
        self.cpu.write(11, bv(0xfffffffffffffff6))
        self.cpu.step(0, 0x1200096b)  # and w11, w11, #7
        self.assertEqual(z.simplify(self.cpu.read(11)).as_long(), 6)
        self.assertTrue(z.is_false(self.cpu.zero))
        self.assertTrue(z.is_true(self.cpu.carry))
        self.cpu.step(1, 0x7200017f)  # tst w11, #1
        self.assertTrue(z.is_true(z.simplify(self.cpu.zero)))
        self.assertTrue(z.is_false(self.cpu.carry))
        self.assertEqual(z.simplify(self.cpu.read(11)).as_long(), 6)
        self.assertEqual(self.cpu.sp, 0)

    def test_opaque_address_is_not_an_integer(self):
        # x0 points at the ledger. The symbolic machine has no address bits.
        for word in (0xb4000040, 0xb5000040, 0x37000040):
            with self.subTest(word=hex(word)), self.assertRaisesRegex(ValueError, "opaque address"):
                self.cpu.step(0, word)

    def test_compare_branch_width(self):
        for word, taken in ((0x34000048, True), (0xb4000048, False),
                            (0x35000048, False), (0xb5000048, True)):
            with self.subTest(word=hex(word)):
                test, target = self.cpu.step(3, word)
                self.assertEqual(z.is_true(z.simplify(test)), taken)
                self.assertEqual(target, 5)

    def test_conditional_target_cannot_be_ret(self):
        # B.NE, CBZ, CBNZ and TBNZ with a displacement of -1 word.
        for word in (0x54ffffe1, 0xb4ffffe8, 0xb5ffffe8, 0x3707ffe8):
            with self.subTest(word=hex(word)):
                _, target = self.cpu.step(1, word)
                self.assertEqual(target, 0)
                with self.assertRaisesRegex(ValueError, "branch before function"):
                    self.cpu.step(0, word)


if __name__ == "__main__":
    unittest.main()
