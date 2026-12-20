"""Opt in with MAKOTOC_METAL on a Mac. Exercise the fixed-width pass on a real map."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

if __package__:
    from . import launch, pressure
else:
    import launch
    import pressure


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL to run on Metal")
class LaunchGPU(unittest.TestCase):
    def test_variable_tail_and_bound_entry(self):
        result = self.exercise(launch.train, fine=True, shortlist=["max128", "max160"])
        self.assertEqual(result["pipelines"]["max160"]["max_threads"], 160)

    def test_archived_pipelines(self):
        result = self.exercise(pressure.train, exact=True)
        self.assertTrue(result["native_arch"].startswith("applegpu_"))
        self.assertNotIn("fixed", result["native_code"])
        self.assertIn("max128", result["native_code"])
        self.assertIn(result["winner"], result["times_ns"])
        self.assertEqual(sum(map(len, result["groups"])), len(result["native_code"]))

    def exercise(self, train, **options):
        a = launch.a
        package = a.HERE.parents[1] / "examples/metal-map"
        spec = importlib.util.spec_from_file_location("pixels", package/"data.py")
        pixels = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(pixels)
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            pixels.generate(out)
            kernel = a.emit(os.environ["MAKOTOC_METAL"], package, "pixels::opaque", factor=1)
            runner = a.runner(out)
            device = a.probe(runner)
            expected = (out/"expected.bin").read_bytes()
            items = len(expected)//4
            self.assertNotEqual(items%128, 0)
            dst = out/"actual.bin"

            def build(name, source):
                lib = a.compile_library(source, out/name)
                return lib, a.probe(runner, lib)

            def measure(libs):
                for i in range(4):
                    sweep = {}
                    for name in (list(libs) if i%2==0 else list(libs)[::-1]):
                        data = json.loads(subprocess.check_output([
                            runner, libs[name], "128", str(items), "1", out/"pixels.bin",
                            dst, "1", str(kernel["input_words"])]))
                        self.assertEqual(data["registry_id"], device["registry_id"])
                        self.assertEqual(dst.read_bytes(), expected)
                        sweep[name] = data["gpu_ns"][0], a.digest(dst)
                    yield sweep

            source, library, result = train(
                kernel["source"], "mk_map", device, 128, items, build, measure, **options)
            self.assertEqual(source, library.with_suffix(".metal").read_text())
            self.assertEqual(result["libraries"][result["winner"]], a.digest(library))
            return result
