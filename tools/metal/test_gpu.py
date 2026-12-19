"""Opt in with MAKOTOC_METAL=/path/to/makotoc on a Mac with Metal tools."""

import importlib.util
import os
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile
import unittest

if __package__:
    from . import autotune as a
else:
    import autotune as a


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for the GPU test")
class MetalIntegration(unittest.TestCase):
    def test_64_bit_rotations_on_both_sides_of_a_word_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            example = a.HERE.parents[1] / "examples/metal-map/Kamotsu.toml"
            (root / "Kamotsu.toml").write_bytes(example.read_bytes())
            # Every bit is exercised on its own in both halves, plus inputs
            # with overlapping set bits. Include a partial final GPU group.
            rng = Random(287)
            inputs = [1 << k for k in range(64)] + [rng.getrandbits(64) for _ in range(193)]
            src, dst = root / "in.bin", root / "out.bin"
            src.write_bytes(b"".join(struct.pack("<Q", x) for x in inputs))
            runner = a.runner(root)
            for n in [1, 16, 31, 32, 33, 48, 63]:
                with self.subTest(shift=n):
                    expr = f"((x >> {n}) | (x <<% {64 - n})) as% u32"
                    sig = "pub fn sample(x: u64) -> u32"
                    (root / "src/pixels.mkt").write_text(f"{sig} {{ {expr} }}\n")
                    (root / "src/pixels.spec.mkt").write_text(
                        f"{sig} ensures result == ({expr});\n"
                        "example sample(0) == 0;\n"
                        "example sample(0xffffffffffffffffu64) == 0xffffffffu32;\n"
                        "example sample(0) != 1;\n")
                    code = a.emit(os.environ["MAKOTOC_METAL"], root, "pixels::sample", factor=4)
                    self.assertIn("as_type<uint2>", code["source"])
                    lib = a.compile_library(code["source"], root / "rotate")
                    subprocess.check_output([runner, lib, "64", str(len(inputs)), "1", src, dst, "4", "2"])
                    reference = b"".join(struct.pack("<I", ((x >> n) | (x << (64 - n))) & 0xffffffff)
                                         for x in inputs)
                    self.assertEqual(dst.read_bytes(), reference)

    def test_packed_arrays_partial_groups_replay_and_bad_reference(self):
        package = a.HERE.parents[1] / "examples/metal-map"
        spec = importlib.util.spec_from_file_location("pixel_data", package / "data.py")
        data = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(data)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            data.generate(root)
            src = root / "pixels.bin"
            ref = root / "expected.bin"
            out = root / "run"

            def run():
                return a.run_map(os.environ["MAKOTOC_METAL"], package, "pixels::opaque",
                                 src, ref, out, rounds=3, reps=3, budget=4)

            cold = run()
            self.assertFalse(cold["cache_hit"])
            self.assertEqual(cold["context"]["items"], 65539)
            self.assertEqual({x["items_per_thread"] for x in cold["context"]["candidates"]},
                             {1, 2, 4})
            hot = run()
            self.assertTrue(hot["cache_hit"])
            self.assertEqual(cold["key"], hot["key"])
            result = (out / "result.json").read_bytes()
            winner = hot["context"]["pipelines"][hot["winner"]["name"]]
            ref.write_bytes(bytes(ref.stat().st_size))
            with self.assertRaisesRegex(ValueError, "reference mismatch"):
                run()
            self.assertEqual(result, (out / "result.json").read_bytes())
            for key in ("library", "source"):
                self.assertEqual(a.digest(out / hot[key]), winner[key])


if __name__ == "__main__":
    unittest.main()
