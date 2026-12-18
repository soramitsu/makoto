"""Archive-independent controls for full linked text comparisons."""
import unittest

if __package__:
    from .payment_verify import bind_call, leading_edits, residual_edits
else:
    from payment_verify import bind_call, leading_edits, residual_edits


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


class LeadingEdits(unittest.TestCase):
    def setUp(self):
        self.offset = 12
        self.start = self.offset + 761*4
        count, kind = bytes.fromhex("eb7a68f8"), bytes.fromhex("a3696838")
        end = bytes((989-763)*4 + 16)
        self.before = bytes(self.start) + count + kind + end
        self.after = bytes(self.start) + kind + count + end

    def test_swap_exact_pair(self):
        self.assertEqual(leading_edits(self.before, self.after, self.offset),
                         {"batch_words": [761, 762], "changed_bytes": 6})

    def test_all_other_edits_rejected(self):
        for j in (0, self.start-1, *range(self.start, self.start+9), len(self.after)-1):
            edited = bytearray(self.after)
            edited[j] ^= 1
            with self.subTest(j=j), self.assertRaisesRegex(ValueError, "text edits"):
                leading_edits(self.before, edited, self.offset)

    def test_malformed_or_unchanged(self):
        for old, new, base in ((self.after, self.before, self.offset),
                               (self.before, self.before, self.offset),
                               (self.before, self.after[:-1], self.offset),
                               (self.before, self.after, self.offset+1),
                               (self.before, self.after, -4)):
            with self.subTest(base=base), self.assertRaises(ValueError):
                leading_edits(old, new, base)


class CallBinding(unittest.TestCase):
    def test_cross_build_or_incomplete_proof(self):
        proof = dict(variant="leading", batch="image", ofuda="release",
                     coverage=dict(scalar=378, sample=578, pointer_frame_and_abi=33))
        args = [proof, "leading", dict(ofuda="release"), dict(ofuda="release"),
                dict(instructions=989, sha256="image"), dict(body="image")]
        bind_call(*args)
        for i, field, replacement in (
                (0, "variant", "residual"), (0, "batch", "other"), (0, "ofuda", "other"),
                (0, "coverage", dict(proof["coverage"], sample=577)),
                (2, "ofuda", "other"), (3, "ofuda", "other"),
                (4, "instructions", 988), (4, "sha256", "other"), (5, "body", "other")):
            edited = args.copy()
            edited[i] = {**edited[i], field: replacement}
            with self.subTest(index=i, field=field), self.assertRaisesRegex(ValueError, "unbound"):
                bind_call(*edited)


if __name__ == "__main__":
    unittest.main()
