"""CPU fixtures for native Metal code grouping and paired launch selection."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import native, pressure
    from .test_launch import GPU, SOURCE
else:
    import native
    import pressure
    from test_launch import GPU, SOURCE


class Pressure(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        self.pipes, self.records, self.times = {}, {}, {}
        self.fault = None

    def build(self, name, text):
        lib = self.out / (name + ".metallib")
        lib.write_text(text)
        pipe = dict(GPU, threadgroup_bytes=0)
        if name.startswith("max"):
            pipe["max_threads"] = int(name[3:])
        pipe.update(self.pipes.get(name, {}))
        return lib, pipe

    def inspect(self, lib, entry, pipe):
        info = dict(arch="applegpu_test", entry=entry, library=native.a.digest(lib),
                    pipeline=dict(pipe), text="a"*64, main_offset=8, text_bytes=64)
        info.update(self.records.get(lib.stem, {}))
        if self.fault == "before" and lib.stem == "max256":
            (self.out / "default.metallib").write_text("changed")
        return info

    def measure(self, libs):
        for i in range(8):
            order = list(libs)
            if i % 2 and self.fault != "order":
                order.reverse()
            sweep = {k: (self.times.get(k, [10]*8)[i], "checked") for k in order}
            if self.fault == "digest":
                sweep["max128"] = (1, "wrong")
            if self.fault == "during":
                libs["default"].write_text("changed")
            yield sweep

    def train(self, **flags):
        return pressure.train(SOURCE, "mk_map", GPU, 128, 1024, self.build, self.measure,
                              inspect=self.inspect, **flags)

    def test_only_time_representatives_at_same_launch(self):
        self.records = {"max128": dict(text="b"*64), "max160": dict(text="b"*64),
                        "max192": dict(main_offset=16)}
        self.pipes = {"max224": dict(threadgroup_bytes=64), "max256": dict(simd_width=16)}
        self.times = {"max128": [7]*8, "max160": [1]*8}
        text, lib, report = self.train(fine=True, exact=True)
        self.assertEqual(report["groups"], [["default", "fixed"], ["max128", "max160"],
                                            ["max192"], ["max224"], ["max256"]])
        self.assertEqual(report["native_arch"], "applegpu_test")
        self.assertEqual(len(report["native_code"]), 7)
        measured = {"default", "max128", "max192", "max224", "max256"}
        for key in ("times_ns", "libraries", "pair_wins"):
            self.assertEqual(set(report[key]), measured)
        self.assertEqual((report["winner"], lib.stem), ("max128", "max128"))
        self.assertEqual(text, lib.read_text())
        self.assertEqual(report["native_code"]["max128"]["library"], native.a.digest(lib))

    def test_single_group_keeps_paired_control_and_prefers_default_on_tie(self):
        # Three pairs are faster, but the two medians tie.
        self.times["max128"] = [9, 10]*3 + [10, 10]
        text, lib, report = self.train()
        self.assertEqual(report["groups"], [["default", "max128", "max256"]])
        self.assertEqual(report["pair_wins"], {"default": 0, "max128": 3})
        self.assertEqual((text, lib.stem, report["winner"]), (SOURCE, "default", "default"))

    def test_faster_median_needs_three_of_four_strict_pair_wins(self):
        self.records = {"max128": dict(text="b"*64), "max256": dict(text="c"*64)}
        # The fastest median wins two pairs and ties two pairs.
        self.times = {"max128": [1, 1]*2 + [1, 19]*2, "max256": [8, 9]*3 + [12, 13]}
        text, lib, report = self.train()
        self.assertEqual(report["pair_wins"], {"default": 0, "max128": 2, "max256": 3})
        self.assertEqual((report["fastest_median"], report["winner"]), ("max128", "max256"))
        self.assertEqual((lib.stem, lib.read_text()), ("max256", text))
        self.times["max256"] = [8, 9]*2 + [12, 13]*2
        self.assertEqual(self.train()[0], SOURCE)

    def test_reject_incompatible_pipeline_before_grouping(self):
        for invalid in (dict(registry_id="different"), dict(max_threads=64), dict(simd_width=30),
                        dict(threadgroup_bytes=-1), dict(threadgroup_bytes=True)):
            self.pipes["max256"] = invalid
            with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, "incompatible"):
                self.train()

    def test_reject_unbound_record_even_for_duplicate_code(self):
        for invalid in (dict(arch="other"), dict(entry="other"), dict(library="0"*64),
                        dict(text="z"*64), dict(text="f"*63),
                        dict(pipeline=dict(GPU, threadgroup_bytes=4))):
            self.records["max256"] = invalid
            with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, "native record"):
                self.train()

    def test_kernel_offset_must_point_inside_text(self):
        self.records["max256"] = dict(main_offset=0)
        self.assertEqual(self.train()[2]["native_code"]["max256"]["main_offset"], 0)
        for offset, size in ((-1, 64), (True, 64), (8.0, 64), (64, 64), (65, 64),
                             (0, 0), (0, True), (8, 64.0)):
            self.records["max256"] = dict(main_offset=offset, text_bytes=size)
            with self.subTest(offset=offset, size=size), self.assertRaises(ValueError):
                self.train()

    def test_reuse_and_timing_checks(self):
        for self.fault in ("before", "during", "digest", "order"):
            with self.subTest(fault=self.fault), self.assertRaises(ValueError):
                self.train()


class NativeSection(unittest.TestCase):
    def extract(self, listing):
        with tempfile.TemporaryDirectory() as tmp:
            obj = Path(tmp) / "compute.o"
            obj.write_bytes(b"HEADcode")
            with patch.object(native.subprocess, "check_output", return_value=listing):
                return native._extract(obj, "__TEXT", "__text")

    def section(self, segment="__TEXT", offset=4, size=4):
        return (f"Section\n  sectname __text\n   segname {segment}\n"
                f"      addr 0x1000\n      size {size:#x}\n    offset {offset}\n")

    def test_unique_segment_and_exact_end(self):
        listing = self.section("__OTHER") + self.section()
        self.assertEqual(self.extract(listing), (0x1000, b"code"))

    def test_reject_missing_ambiguous_and_out_of_bounds_sections(self):
        for listing in (self.section("__OTHER"), self.section()*2, self.section(offset=0),
                        self.section(size=0), self.section(size=5), self.section(offset=9)):
            with self.subTest(listing=listing), self.assertRaises(ValueError):
                self.extract(listing)


if __name__ == "__main__":
    unittest.main()
