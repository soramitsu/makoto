"""Exercise scheduling, correctness checks and persistent cache validation."""

import json
from pathlib import Path
import tempfile
import unittest

if __package__:
    from . import autotune as a
    from .test_model import DEVICE, KERNEL
else:
    import autotune as a
    from test_model import DEVICE, KERNEL


class Tune(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.cache = Path(temporary.name)
        self.calls = []

    def measure(self, row, r):
        self.calls.append((row["name"], r))
        return (10 if row["name"] == "first" else 2), str(r)

    def run_tune(self, measure=None, **options):
        return a.tune(DEVICE, {"first": KERNEL, "second": dict(KERNEL, ops=5)}, 8192,
                      options.pop("identity", {}), measure or self.measure, self.cache,
                      rounds=4, budget=2, widths=[64, 128], **options)

    def test_measured_winner_and_cache_validation(self):
        first = self.run_tune()
        self.assertEqual(len(self.calls), 8)
        self.assertFalse(first["cache_hit"])
        self.assertEqual(first["winner"]["name"], "second")
        self.assertEqual(first["model_ranking"][0]["name"], "first")
        for i in (0, 2):
            self.assertEqual(first["orders"][i], first["orders"][i + 1][::-1])
        self.assertTrue(self.run_tune()["cache_hit"])
        self.assertEqual(self.calls[8:], [("second", 0)])
        self.assertNotEqual(first["key"], self.run_tune(identity={"input": 2})["key"])
        self.assertFalse(self.run_tune(refresh=True)["cache_hit"])

    def test_differing_outputs_or_bad_time_stop_selection(self):
        with self.assertRaisesRegex(ValueError, "mismatch"):
            self.run_tune(lambda row, r: (1, row["name"]))
        for duration in (0, -5, float("nan"), float("inf"), True):
            with self.assertRaisesRegex(ValueError, "elapsed"):
                self.run_tune(lambda row, r: (duration, str(r)))
        self.assertEqual(list(self.cache.iterdir()), [])

    def test_invalid_cache_and_revalidation_reject(self):
        first = self.run_tune()
        with self.assertRaisesRegex(ValueError, "elapsed"):
            self.run_tune(lambda row, r: (float("nan"), str(r)))
        with self.assertRaisesRegex(ValueError, "revalidation"):
            self.run_tune(lambda row, r: (1, "wrong"))
        path = self.cache / (first["key"] + ".json")
        record = json.loads(path.read_bytes())
        record["winner"]["width"] += 1
        a.write_json(path, record)
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            self.run_tune()
        record["context"]["device"]["max_threads"] = 17
        a.write_json(path, record)
        with self.assertRaisesRegex(ValueError, "identity"):
            self.run_tune()

    def test_device_and_full_ranking_affect_cache(self):
        args = ({"first": KERNEL}, 8192, {}, self.measure, self.cache)
        with self.assertRaisesRegex(ValueError, "another device"):
            a.tune(dict(DEVICE, registry_id="changed"), *args)
        first = a.tune(DEVICE, *args, budget=1, widths=[128])
        more = a.tune(DEVICE, *args, budget=1, widths=[128, 256])
        self.assertEqual(first["winner"], more["winner"])
        self.assertNotEqual(first["key"], more["key"])
        self.assertFalse(more["cache_hit"])


if __name__ == "__main__":
    unittest.main()
