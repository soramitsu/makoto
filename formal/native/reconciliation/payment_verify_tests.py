"""Archive-independent controls for full linked text comparisons."""
from pathlib import Path
import struct
import unittest
from unittest.mock import patch

if __package__:
    from . import payment_verify as check
else:
    import payment_verify as check

bind_call = check.bind_call
leading_edits = check.leading_edits
residual_edits = check.residual_edits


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


class CollectedText(unittest.TestCase):
    def test_edits_are_exact_even_outside_the_kernel(self):
        offset = 24
        a, b = bytearray(4096), bytearray(4096)
        for pc, (old, new) in check.FEE_LOADS.items():
            struct.pack_into("<I", a, offset + pc*4, old)
            struct.pack_into("<I", b, offset + pc*4, new)
        report = check.collected_edits(a, b, offset)
        self.assertEqual(report["batch_words"], [762, 764, 784, 785, 787, 788, 796, 805, 806, 894])
        for i in (0, offset, *(offset + pc*4 for pc in check.FEE_LOADS), len(b)-1):
            bad = b.copy()
            bad[i] ^= 1
            with self.subTest(i=i), self.assertRaisesRegex(ValueError, "text edits"):
                check.collected_edits(a, bad, offset)
        for old, new, start in ((b, a, offset), (a, b, 1), (a, b[:-1], offset), (a, b, -4)):
            with self.assertRaises(ValueError):
                check.collected_edits(old, new, start)


class TwoBuildGate(unittest.TestCase):
    def test_last_block_and_missing_block(self):
        data = dict(timing=dict(wall_passes=18, unique_blocks=18))
        self.assertTrue(check.faster(data))
        for count, passes in ((36, 36), (36, 35), (35, 35), (0, 0)):
            data["paired_timing"] = dict(wall_passes=passes, unique_blocks=count)
            self.assertEqual(check.faster(data), count == passes == 36)

    def test_mutated_timing_link(self):
        links = {"chain": "a", "slices": "b"}
        one = dict(batch="kernel", images=links)
        two = dict(batch="kernel", images={"chain": "ac", "slices": "bc"})

        def compare(a, b):
            digest = links[a.parent.name]
            return dict(image_sha256=digest, rebuild_sha256=digest + "c", function_sha256="kernel")

        with patch.object(check.base.verify, "compare_images", side_effect=compare):
            args = (Path("one"), Path("two"), one)
            self.assertEqual(set(check.bind_repeat(*args, two)), set(links))
            for edited in (dict(two, batch="other"), dict(two, images=links),
                           dict(two, images=dict(two["images"], slices="bc1"))):
                with self.assertRaisesRegex(ValueError, "unbound timing repeat"):
                    check.bind_repeat(*args, edited)

    def test_reused_blocks_rejected_even_against_reference(self):
        def replay(root, build, seen):
            seen.add("reference block")
        with patch.object(check.matched, "replay", side_effect=replay):
            with self.assertRaisesRegex(ValueError, "reused reference timings"):
                check.payment.compare("a", "b", exclude={"reference block"})


class CallBinding(unittest.TestCase):
    def test_cross_build_or_incomplete_proof(self):
        linked = dict(first=1, adapter=2, batch=3, panic=4, closure_sha256="closure",
                      adapter_sha256="bridge", batch_sha256="image", image_sha256=check.IMAGES["leading"])
        proof = dict(variant="leading", batch="image", ofuda="release", linked_image=dict(linked),
                     coverage=dict(scalar=378, sample=578, pointer_frame_and_abi=33))
        args = [proof, "leading", dict(ofuda="release"), dict(ofuda="release"),
                dict(instructions=989, sha256="image"), dict(body="image"), linked]
        bind_call(*args)
        for key in linked:
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "unbound"):
                bind_call(*args[:-1], {**linked, key: "changed"})
        with self.assertRaisesRegex(ValueError, "unbound"):
            bind_call(*args[:-1], {})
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
