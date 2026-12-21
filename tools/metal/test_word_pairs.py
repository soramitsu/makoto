"""Unsigned long carry lowering and optional device checks against Python."""
import os
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile
import unittest

if __package__:
    from . import autotune, word_pairs
else:
    import autotune
    import word_pairs


POLICIES = ("left", "right", "early", "packed", "choose")
HELPER = """static inline __attribute__((always_inline)) void mk_device_7(ulong a, ulong b, thread ulong *out) {
    ulong v0;
    ulong v1;
    ulong v2;
    v0 = a;
    v1 = b;
    v2 = v0 + v1;
    *out = v2;
}
"""
SOURCE = """#include <metal_stdlib>
using namespace metal;
""" + HELPER + """
kernel void mk_map(device const ulong *inputs [[buffer(0)]],
                   device ulong *outputs [[buffer(1)]],
                   constant uint &count [[buffer(2)]],
                   uint i [[thread_position_in_grid]]) {
    if (2*i >= count) return;
    ulong sum;
    mk_device_7(inputs[2*i], inputs[2*i+1], &sum);
    outputs[i] = sum;
}
"""


class WordPairs(unittest.TestCase):
    def test_variants_and_lane_locals(self):
        batch = HELPER.replace("mk_device_7", "mk_batch2_7").replace("v1", "l1_v1")
        source = batch + HELPER
        choices = word_pairs.variants(source)
        self.assertEqual(choices["plain"], source)
        self.assertCountEqual(choices, ("plain", *POLICIES))
        for policy in POLICIES:
            with self.subTest(policy=policy):
                text, count = word_pairs.lower(source, policy)
                self.assertEqual(count, 2)
                self.assertEqual(choices[policy], text)
                name = "mk_pair_add_" + policy
                self.assertEqual(text.count("ulong " + name + "("), 1)
                self.assertIn(f"v2 = {name}(v0, l1_v1);", text)
                self.assertIn(f"v2 = {name}(v0, v1);", text)

    def test_skip_nonlocal_mixed_or_nonscalar_additions(self):
        for source in (HELPER.replace("mk_device_7", "mk_entry"),
                       HELPER.replace("ulong v0;", "uint v0;"),
                       HELPER.replace("ulong v2;", "uint v2;"),
                       HELPER.replace("v0 + v1", "a + v1"),
                       HELPER.replace("v0 + v1", "v0 + 1ul"),
                       HELPER.replace("v0 + v1", "v0 + v1 + v0"),
                       HELPER.replace("v0 + v1", "v0 + v1[0]"),
                       HELPER.replace("v2 = v0 + v1;", "if (a) { v2 = v0 + v1; }")):
            with self.subTest(source=source):
                self.assertEqual(word_pairs.variants(source), {"plain": source})
                self.assertEqual(word_pairs.lower(source, "left"), (source, 0))

    def test_reject_unknown_policy_and_helper_collision(self):
        with self.assertRaises(ValueError):
            word_pairs.lower(SOURCE, "unknown")
        text, _ = word_pairs.lower(SOURCE, "early")
        with self.assertRaises(ValueError):
            word_pairs.lower(text, "early")


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for GPU tests")
class WordPairsGPU(unittest.TestCase):
    def test_each_policy_matches_full_width_python_addition(self):
        mask = (1 << 64) - 1
        edges = [0, 1, 2, (1 << 31)-1, 1 << 31, (1 << 32)-1, 1 << 32,
                 (1 << 32)+1, (1 << 63)-1, 1 << 63, mask-1, mask]
        pairs = [(x, y) for x in edges for y in edges]
        rng = Random(53)
        pairs.extend((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(1025))
        expected = b"".join(struct.pack("<Q", (x+y) & mask) for x, y in pairs)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            runner = autotune.runner(root)
            src = root / "inputs.bin"
            src.write_bytes(b"".join(struct.pack("<QQ", x, y) for x, y in pairs))
            choices = word_pairs.variants(SOURCE)
            self.assertCountEqual(choices, ("plain", *POLICIES))
            for policy, text in choices.items():
                with self.subTest(policy=policy):
                    lib = autotune.compile_library(text, root / policy)
                    dst = root / (policy + ".bin")
                    # The runner counts 32-bit outputs. One thread writes a pair.
                    subprocess.check_output([runner, lib, "64", str(2*len(pairs)), "1",
                                             src, dst, "2", "2"])
                    self.assertEqual(dst.read_bytes(), expected)


if __name__ == "__main__":
    unittest.main()
