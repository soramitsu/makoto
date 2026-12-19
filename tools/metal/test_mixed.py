"""Mixed rotation policy selection and opt-in Metal correctness checks."""
import json
import os
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import pgo
else:
    import pgo


class MixedProfiles(unittest.TestCase):
    def test_distinct_maps_preserve_first_binary_and_each_launch_abi(self):
        candidates = {
            "default": dict(items_per_thread=1, input_words=2),
            "duplicate": dict(items_per_thread=1, input_words=2),
            "different": dict(items_per_thread=1, input_words=2),
            "batch": dict(items_per_thread=4, input_words=2),
            "stride": dict(items_per_thread=1, input_words=4),
        }
        with tempfile.TemporaryDirectory() as tmp:
            libs = {name: Path(tmp)/(name+".metallib") for name in candidates}
            for name, path in libs.items():
                path.write_bytes(b"alternate" if name == "different" else b"shared")
            pipes = {name: {"label": name} for name in candidates}
            kept = pgo.distinct_maps(candidates, libs, pipes)
            self.assertEqual(list(kept), ["default", "different", "batch", "stride"])
            for name, pipe in kept.items():
                self.assertEqual(pipe, pipes[name])

    def test_mixed_and_schedule_modes_are_exclusive(self):
        with patch.object(pgo.subprocess, "check_output") as run:
            with self.assertRaisesRegex(ValueError, "one Metal profiling mode"):
                pgo.emit("makotoc", ".", "pixels::sample",
                         schedule_arithmetic=True, mixed_rotations=True)
            run.assert_not_called()


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for GPU tests")
class MixedGPU(unittest.TestCase):
    def test_driver_reuse_keeps_mode_even_if_sources_collapse(self):
        # This item contains no rotations. Its profile has the same
        # candidate set under both modes, so the driver identity matters.
        package = pgo.a.HERE.parents[1]/"examples/metal-map"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inputs, reference = root/"inputs", root/"reference"
            inputs.write_bytes(b"".join(struct.pack("<III", i, 9, 93) for i in range(129)))
            reference.write_bytes(b"".join(struct.pack("<I", 0xff00095d | i << 16) for i in range(129)))
            out = root/"run"

            def run(mixed, reuse):
                return pgo.train_map(os.environ["MAKOTOC_METAL"], package, "pixels::opaque",
                                     inputs, reference, out, rounds=3, reps=1, budget=2,
                                     widths=(64,), reuse=reuse, mixed_rotations=mixed)

            result = run(True, False)
            data = json.loads((out/result["profile"]).read_bytes())
            self.assertIs(data["identity"]["mixed_rotations"], True)
            self.assertEqual(run(True, True), dict(result, reused=True))
            with self.assertRaisesRegex(ValueError, "another workload"):
                run(False, True)

    def test_all_mixed_rotations_match_python(self):
        # Separate inputs distinguish opposite rotations, even when a compiler
        # changes both directions at once. Include a whole-word exchange.
        right, left = (1, 16, 24, 32), (1, 16, 24)
        terms = [f"((x >> {n}) | (x <<% {64-n}))" for n in right]
        terms += [f"((y <<% {n}) | (y >> {64-n}))" for n in left]
        expr = "(" + " ^ ".join(terms) + ") as% u32"
        sig = "pub fn sample(x: u64, y: u64) -> u32"
        ones = "0xffffffffffffffffu64"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/"src").mkdir()
            package = pgo.a.HERE.parents[1]/"examples/metal-map"
            (root/"Kamotsu.toml").write_bytes((package/"Kamotsu.toml").read_bytes())
            (root/"src/pixels.mkt").write_text(f"{sig} {{ {expr} }}\n")
            (root/"src/pixels.spec.mkt").write_text(
                f"{sig} ensures result == ({expr});\n"
                "example sample(0, 0) == 0;\n"
                f"example sample({ones}, {ones}) == 0xffffffffu32;\n"
                "example sample(0, 0) != 1;\n")
            bundle = pgo.emit(os.environ["MAKOTOC_METAL"], root, "pixels::sample",
                              mixed_rotations=True)
            variants = [v for v in bundle["variants"] if v["items_per_thread"] == 4]
            self.assertCountEqual([v["policy"] for v in variants], [
                "default", "funnel_single", "funnel_half", "funnel_other",
                "funnel_single_half", "funnel_single_other", "funnel_half_other",
                "funnel_all", "shuffle_half", "shuffle_half_single",
                "shuffle_half_other", "shuffle_half_both",
            ])
            self.assertEqual(bundle["variants"][0]["policy"], "default")
            rng = Random(49)
            pairs = [(1 << n, 0) for n in range(64)] + [(0, 1 << n) for n in range(64)]
            pairs += [(rng.getrandbits(64), rng.getrandbits(64)) for _ in range(129)]
            src, dst = root/"in.bin", root/"out.bin"
            src.write_bytes(b"".join(struct.pack("<QQ", x, y) for x, y in pairs))
            expected = bytearray()
            for x, y in pairs:
                value = 0
                for n in right:
                    value ^= (x >> n) | (x << (64-n))
                for n in left:
                    value ^= (y << n) | (y >> (64-n))
                expected.extend(struct.pack("<I", value & 0xffffffff))
            runner = pgo.a.runner(root)
            for v in variants:
                with self.subTest(policy=v["policy"]):
                    self.assertEqual(v["input_words"], 4)
                    lib = pgo.a.compile_library(v["source"], root/pgo.tag(v))
                    dst.unlink(missing_ok=True)
                    subprocess.check_output([runner, lib, "64", str(len(pairs)), "1",
                                             src, dst, "4", "4"])
                    self.assertEqual(dst.read_bytes(), expected)


if __name__ == "__main__":
    unittest.main()
