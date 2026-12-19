"""CPU-only tests for the Metal launch model."""

import json
import unittest

if __package__:
    from .model import rank
else:
    from model import rank


DEVICE = dict(simd_width=32, max_threads=1024, threadgroup_bytes=32768)
KERNEL = dict(simd_width=32, max_threads=1024, threadgroup_bytes=0,
              input_bytes=8, output_bytes=4, ops=3, items_per_thread=1)


class LaunchModel(unittest.TestCase):
    def test_limits_and_simd_are_pipeline_specific(self):
        pipelines = {"small": dict(KERNEL, simd_width=16, max_threads=50),
                     "large": KERNEL, "oversized": dict(KERNEL, threadgroup_bytes=32769)}
        rows = rank(dict(DEVICE, max_threads=80), pipelines, 100)
        self.assertCountEqual([(r["name"], r["width"]) for r in rows],
                              [("small", 16), ("small", 32), ("small", 48),
                               ("large", 32), ("large", 64)])
        self.assertEqual(rank(DEVICE, {"p": KERNEL}, 128, [-1, 0, 16, 1025]), [])

    def test_default_search_cap_can_be_overridden(self):
        rows = rank(DEVICE, {"k": KERNEL}, 1024)
        self.assertEqual({r["width"] for r in rows}, set(range(32, 513, 32)))
        rows = rank(DEVICE, {"k": KERNEL}, 1024, [1024, 1024])
        self.assertEqual([r["width"] for r in rows], [1024])

    def test_stable_order_and_shared_width_generator(self):
        inputs = {"b": KERNEL, "a": KERNEL}
        rows = rank(DEVICE, inputs, 8192, iter([64, 128, 64]))
        self.assertEqual(rows, rank(DEVICE, dict(reversed(list(inputs.items()))),
                                    8192, [128, 64]))
        self.assertEqual([r["name"] for r in rows], ["a", "b", "a", "b"])
        self.assertEqual(json.loads(json.dumps(rows, allow_nan=False)), rows)

    def test_full_resource_budget_and_scratch_pressure(self):
        pipelines = {"one": dict(KERNEL, threadgroup_bytes=32768), "many": KERNEL}
        full, single = rank(DEVICE, pipelines, 65536, [128])
        self.assertEqual((full["concurrent_groups"], full["occupancy"]), (8, 1))
        self.assertEqual((single["concurrent_groups"], single["occupancy"]), (1, 1/8))
        self.assertLess(full["score"], single["score"])
        self.assertEqual(rank(dict(DEVICE, threadgroup_bytes=0), {"k": KERNEL}, 1)[0]["width"], 32)

    def test_tail_and_batch_rounding(self):
        row, = rank(DEVICE, {"k": dict(KERNEL, items_per_thread=4)}, 513, [128])
        self.assertEqual((row["threads"], row["groups"]), (129, 2))
        self.assertEqual(row["utilization"], 513 / 1024)
        self.assertEqual(row["occupancy"], 1)
        for items in (1, 31, 32, 33, 2**32-1):
            for row in rank(DEVICE, {"k": KERNEL}, items):
                self.assertTrue(0 < row["utilization"] <= 1)
                self.assertTrue(0 < row["occupancy"] <= 1)
                self.assertGreater(row["score"], 0)

    def test_cost_reflects_work_and_traffic(self):
        rows = rank(DEVICE, {"base": KERNEL, "more": dict(KERNEL, ops=4),
                             "bytes": dict(KERNEL, output_bytes=12)}, 4096, [128])
        self.assertEqual([r["name"] for r in rows], ["base", "more", "bytes"])
        self.assertEqual(rows[2]["score"] - rows[0]["score"], 2)

    def test_invalid_probe_and_workload(self):
        for items in (True, -1, 0, 1.5, 2**32):
            with self.assertRaises(ValueError):
                rank(DEVICE, {"p": KERNEL}, items)
        for field, value in (("simd_width", 0), ("max_threads", 0), ("threadgroup_bytes", -1),
                             ("items_per_thread", 3), ("input_bytes", -1), ("ops", False)):
            with self.assertRaises(ValueError):
                rank(DEVICE, {"p": dict(KERNEL, **{field: value})}, 128)
        with self.assertRaises(ValueError):
            rank(DEVICE, {"p": {}}, 128)
        with self.assertRaises(ValueError):
            rank(DEVICE, {"p": KERNEL}, 128, [32.0])


if __name__ == "__main__":
    unittest.main()
