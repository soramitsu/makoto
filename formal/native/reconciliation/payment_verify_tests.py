"""Archive-independent controls for the payment-first to residual text comparison."""
import unittest

if __package__:
    from .payment_verify import residual_edits
else:
    from payment_verify import residual_edits


class ResidualEdits(unittest.TestCase):
    def setUp(self):
        self.offset = 64
        self.before = bytes(self.offset + 989*4 + 32)
        self.after = bytearray(self.before)
        for word in range(837, 844):
            self.after[self.offset + word*4 + 3] = 1

    def test_batch_relative_word_indices(self):
        report = residual_edits(self.before, self.after, self.offset)
        self.assertEqual(report, {"batch_words": list(range(837, 844)), "changed_bytes": 7})

    def test_change_outside_window(self):
        for index in (0, self.offset + 837*4 - 1, self.offset + 844*4, len(self.before)-1):
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "text edits"):
                changed = self.after.copy()
                changed[index] ^= 1
                residual_edits(self.before, changed, self.offset)

    def test_missing_edit(self):
        self.after[self.offset + 842*4 + 3] = 0
        with self.assertRaisesRegex(ValueError, "text edits"):
            residual_edits(self.before, self.after, self.offset)

    def test_bad_extent(self):
        for after, offset in ((self.after[:-1], self.offset), (self.after, -4),
                              (self.after, self.offset+1), (self.after, self.offset+36)):
            with self.subTest(offset=offset), self.assertRaisesRegex(ValueError, "batch extent"):
                residual_edits(self.before, after, offset)


if __name__ == "__main__":
    unittest.main()
