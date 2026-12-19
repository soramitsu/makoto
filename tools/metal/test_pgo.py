"""Profile validation and opt-in end-to-end Metal tests."""
import importlib.util
import json
import os
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile
import unittest

if __package__:
    from . import pgo
else:
    import pgo

a = pgo.a
PACKAGE = a.HERE.parents[1] / "examples/metal-map"


class Feedback(unittest.TestCase):
    def setUp(self):
        self.target = {"registry_id": "9"}
        self.bundle = dict(core="core", item="pixels::opaque", device_function=False,
                           set="s", variants=[{"id": "one"}, {"id": "two"}])
        self.identity = dict(reference="a"*64, widths=[128], rounds=3, budget=2)
        self.checks = [self.identity["reference"]]*3
        self.row = dict(id="one", width=128, ns=[20, 23, 21], checks=self.checks,
                        pipeline=dict(self.target, simd_width=32, max_threads=512))

    def feedback(self, *rows):
        return pgo.feedback(self.bundle, self.target, self.identity, rows, self.checks)

    def test_requires_matched_complete_measurements_with_baseline(self):
        self.assertEqual(self.feedback(self.row)["records"][0], self.row)
        for bad in [dict(ns=[1, 2]), dict(ns=[1, 2, False]), dict(width=129), dict(width=1024),
                    dict(id="unknown"), dict(id="two"), dict(checks=["b"*64]*3),
                    dict(pipeline=dict(self.row["pipeline"], registry_id="8"))]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.feedback(dict(self.row, **bad))
        with self.assertRaises(ValueError):
            self.feedback(self.row, self.row)

    def test_cached_profile_validates_name_digest_reference_and_width(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            def read():
                return pgo._cached_map(out, self.bundle, self.target, self.identity)

            def write(profile):
                name = a.fingerprint(profile)+".profile.json"
                a.write_json(out/name, profile)
                a.write_json(out/"result.json", dict(profile=name))
                return out/name

            data = self.feedback(self.row)
            path = write(data)
            self.assertEqual(read(), path)
            data["records"][0]["ns"][0] += 1
            a.write_json(path, data)
            with self.assertRaisesRegex(ValueError, "changed profile"):
                read()
            write(self.feedback(dict(self.row, width=64)))
            with self.assertRaisesRegex(ValueError, "launch"):
                read()
            write(dict(self.feedback(self.row), checks=["d"*64]*3))
            with self.assertRaisesRegex(ValueError, "workload"):
                read()
            a.write_json(out/"result.json", dict(profile="../not-a-profile"))
            with self.assertRaisesRegex(ValueError, "profile name"):
                read()


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for GPU tests")
class ProfileIntegration(unittest.TestCase):
    def test_map_pgo_reuse_and_failure_preserve_the_last_good_result(self):
        spec = importlib.util.spec_from_file_location("pixel_data", PACKAGE / "data.py")
        data = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(data)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            data.generate(root)
            src, ref, out = root/"pixels.bin", root/"expected.bin", root/"result"

            def train(reuse=False):
                return pgo.train_map(os.environ["MAKOTOC_METAL"], PACKAGE, "pixels::opaque",
                                     src, ref, out, rounds=3, reps=3, budget=3,
                                     widths=iter([128]), reuse=reuse)

            cold, hot = train(), train(True)
            self.assertEqual(dict(cold, reused=True), hot)
            self.assertEqual(cold["width"], 128)
            for key in ("source", "library"):
                self.assertTrue(cold[key].startswith(a.digest(out/cold[key])))
            profile = json.loads((out/cold["profile"]).read_bytes())
            self.assertEqual(len(profile["records"]), 3)
            self.assertEqual(profile["orders"][0], profile["orders"][1][::-1])
            previous = (out/"result.json").read_bytes()
            ref.write_bytes(bytes(ref.stat().st_size))
            with self.assertRaises(ValueError):
                train(True)
            with self.assertRaisesRegex(ValueError, "reference mismatch"):
                train()
            self.assertEqual(previous, (out/"result.json").read_bytes())

    def test_all_generated_rotation_policies_match_python(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/"src").mkdir()
            (root/"Kamotsu.toml").write_bytes((PACKAGE/"Kamotsu.toml").read_bytes())
            rng = Random(46)
            xs = [1 << k for k in range(64)] + [rng.getrandbits(64) for _ in range(193)]
            src, dst = root/"in.bin", root/"out.bin"
            src.write_bytes(b"".join(struct.pack("<Q", x) for x in xs))
            runner = a.runner(root)
            for n in (1, 16, 31, 32, 33, 48, 63):
                sig = "pub fn sample(x: u64) -> u32"
                expr = f"((x >> {n}) | (x <<% {64 - n})) as% u32"
                (root/"src/pixels.mkt").write_text(f"{sig} {{ {expr} }}\n")
                (root/"src/pixels.spec.mkt").write_text(
                    f"{sig} ensures result == ({expr});\n"
                    "example sample(0) == 0;\n"
                    "example sample(0xffffffffffffffffu64) == 0xffffffffu32;\n"
                    "example sample(0) != 1;\n")
                bundle = pgo.emit(os.environ["MAKOTOC_METAL"], root, "pixels::sample")
                expected = b"".join(struct.pack("<I", ((x >> n) | (x << (64-n))) & 0xffffffff)
                                    for x in xs)
                variants = [v for v in bundle["variants"] if v["items_per_thread"] == 4]
                self.assertEqual({v["policy"] for v in variants},
                                 {"default", "native", "scalar"} | ({"swizzle"} if n % 16 == 0 else set()))
                for v in variants:
                    with self.subTest(shift=n, policy=v["policy"]):
                        lib = a.compile_library(v["source"], root/"rotate")
                        subprocess.check_output([runner, lib, "64", str(len(xs)), "1", src, dst, "4", "2"])
                        self.assertEqual(dst.read_bytes(), expected)


if __name__ == "__main__":
    unittest.main()
