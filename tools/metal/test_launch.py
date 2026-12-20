"""A CPU fixture for fixed-width Metal generation and selection."""
from pathlib import Path
import tempfile
import unittest

if __package__:
    from . import launch
else:
    import launch


SOURCE = """kernel void mk_map_other() {}
kernel void mk_map(device uint *a [[buffer(0)]], uint i [[thread_position_in_grid]]) {
    a[i] = i;
}
"""
GPU = dict(registry_id="d", simd_width=32, max_threads=256)


class Launch(unittest.TestCase):
    def variants(self, source=SOURCE, entry="mk_map", width=128, grid=1024, **kwargs):
        return launch.variants(source, entry, GPU, width, grid, **kwargs)

    def test_one_entry_and_partial_tail(self):
        rows = self.variants(exact=True)
        self.assertEqual(list(rows), ["default", "max128", "max256", "fixed"])
        self.assertEqual(rows["default"], SOURCE)
        self.assertEqual(rows["max128"].replace("[[max_total_threads_per_threadgroup(128)]]\n",""), SOURCE)
        self.assertIn("\n[[required_threads_per_threadgroup(128,1,1)]]\nkernel void mk_map(",rows["fixed"])
        self.assertNotIn("fixed", self.variants(exact=True, grid=1025))
        self.assertNotIn("fixed", self.variants())
        self.assertEqual(list(self.variants(fine=True)),
                         ["default", "max128", "max160", "max192", "max224", "max256"])

    def test_reject_bad_contract(self):
        for args in [dict(source=SOURCE*2), dict(entry="bad.*"), dict(entry="missing"),
                     dict(width=33), dict(width=0), dict(width=512), dict(grid=True),
                     dict(source=self.variants()["max128"])]:
            with self.subTest(args=args), self.assertRaises(ValueError):
                self.variants(**args)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        self.pipe = dict(GPU)
        self.times = [10, 7, 19, 6]
        self.fault = None

    def build(self, name, text):
        lib = self.out / (name + ".metallib")
        lib.write_text(text)
        return lib, self.pipe

    def measure(self, libs):
        for i, elapsed in enumerate(self.times):
            order = list(libs)
            if i % 2 and self.fault != "order":
                order.reverse()
            sweep = {k: (elapsed if k=="max128" else 10, "checked") for k in order}
            if self.fault == "digest":
                sweep["max128"] = (5,"wrong")
            if self.fault == "missing":
                del sweep["default"]
            if self.fault == "changed":
                libs["default"].write_text("changed")
            yield sweep

    def train(self, **flags):
        return launch.train(SOURCE,"mk_map",GPU,128,1024,self.build,self.measure,**flags)

    def test_selection_and_tie(self):
        text, lib, report = self.train(shortlist=["max128"])
        self.assertEqual((report["winner"],report["medians_ns"]["max128"]), ("max128", 8.5))
        self.assertEqual(text, self.variants()["max128"])
        self.assertEqual(lib.read_text(),text)
        self.times = [10]*4
        self.assertEqual(self.train()[0], SOURCE)

    def test_no_unverified_winner(self):
        for self.fault in ("digest","missing","order","changed"):
            with self.subTest(self.fault), self.assertRaises(ValueError):
                self.train()
        self.fault = None
        for names in (["bad"], ["default"], [], ["max128","max128"]):
            with self.assertRaises(ValueError):
                self.train(shortlist=names)
        for self.times in ([1,2], [1]*5, [1,2,0,3], [True]*4):
            with self.assertRaises(ValueError):
                self.train()

    def test_device_pipeline_guards(self):
        for invalid in [dict(registry_id="x"),dict(max_threads=64),dict(simd_width=0),dict(simd_width=30)]:
            self.pipe = dict(GPU,**invalid)
            with self.assertRaisesRegex(ValueError,"incompatible"):
                self.train()


if __name__=="__main__":
    unittest.main()
