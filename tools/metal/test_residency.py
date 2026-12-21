"""CPU-only checks for screening, paired selection and library identity."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import residency as r
    from .test_launch import GPU
else:
    import residency as r
    from test_launch import GPU


ENTRY, WIDTH = "mk_map", 128


def record(name, *, text=None, ceiling=WIDTH):
    body = (text or name).encode()
    return dict(arch="applegpu_test", entry=ENTRY, pipeline=dict(
                    GPU, max_threads=ceiling, threadgroup_bytes=0),
                library=sha256(name.encode()).hexdigest(),
                text=sha256(body).hexdigest(), main=sha256(body).hexdigest(),
                text_bytes=64, main_offset=8,
                analysis=dict(ops={"add": 2, "stop": 1}, instructions=3,
                              highest_general_register=7, scratch_stride=None,
                              sites=[], traffic_bytes={}, touched_bytes=0))


def records():
    return {"default": record("default", ceiling=GPU["max_threads"]),
            "tight": record("tight")}


def sweeps(names, times=None, rounds=8):
    """Rotate each pair's starting order and change the output digest each sweep."""
    times = times or {}
    names = list(names)
    for i in range(rounds):
        offset = (i // 2) % len(names)
        order = names[offset:] + names[:offset]
        if i % 2:
            order.reverse()
        yield {k: (times[k][i] if k in times else 10, f"result-{i}") for k in order}


class Screen(unittest.TestCase):
    def test_group_by_text_entry_offset_and_simd_width(self):
        rows = records()
        for name in ("copy", "offset", "simd"):
            rows[name] = record(name, text="default")
        rows["offset"]["main_offset"] += 4
        rows["simd"]["pipeline"]["simd_width"] = 16
        measured, excluded = r.screen(rows, ENTRY, GPU, WIDTH)
        self.assertEqual(measured, ["default", "tight", "offset", "simd"])
        self.assertEqual(excluded, {"copy": "same code as default"})

    def test_unknown_decode_cannot_establish_absence_of_scratch(self):
        good = record("tight")["analysis"]
        for bad in ({}, None, dict(good, unsupported="truncated"), dict(good, sites=None),
                    {k: v for k, v in good.items() if k != "traffic_bytes"},
                    dict(good, traffic_bytes=[]), dict(good, ops=None),
                    dict(good, ops={"stop": 1}, instructions=True),
                    dict(good, ops={"stop": 1, 5: 2}),
                    dict(good, instructions=4), dict(good, ops={"add": 3}),
                    dict(good, ops={"stop": 2, "add": 1}),
                    dict(good, ops={"stop": True, "add": 2}),
                    dict(good, ops={"stop": 1, "add": 3, "xor": -1})):
            rows = records()
            rows["tight"]["analysis"] = bad
            with self.subTest(analysis=bad):
                self.assertEqual(r.screen(rows, ENTRY, GPU, WIDTH),
                                 (["default"], {"tight": "unknown"}))
                rows["default"]["analysis"] = bad
                with self.assertRaises(ValueError):
                    r.screen(rows, ENTRY, GPU, WIDTH)
        rows = records()
        del rows["tight"]["analysis"]
        self.assertEqual(r.screen(rows, ENTRY, GPU, WIDTH)[0], ["default"])

    def test_reject_local_access_even_when_other_signals_are_clear(self):
        for key, value in (("sites", [[0, "threadgroup_store", 0, 4]]),
                           ("traffic_bytes", {"threadgroup_load": 4}),
                           ("ops", {"stop": 1, "stack_load": 2}),
                           ("ops", {"stop": 1, "threadgroup_store": 2}),
                           ("threadgroup_bytes", 64)):
            rows = records()
            field = "pipeline" if key == "threadgroup_bytes" else "analysis"
            rows["tight"][field][key] = value
            with self.subTest(key=key, value=value):
                self.assertEqual(r.screen(rows, ENTRY, GPU, WIDTH),
                                 (["default"], {"tight": "local memory"}))
                rows["default"][field][key] = value
                with self.assertRaises(ValueError):
                    r.screen(rows, ENTRY, GPU, WIDTH)

    def test_missing_reference_or_invalid_launch(self):
        for rows in ({}, {"tight": record("tight")}, dict(reversed(list(records().items())))):
            with self.assertRaises(ValueError):
                r.screen(rows, ENTRY, GPU, WIDTH)
        for width in (0, True, 31, 128.0, 512):
            with self.subTest(width=width), self.assertRaises(ValueError):
                r.screen(records(), ENTRY, GPU, width)
        with self.assertRaises(ValueError):
            r.screen(records(), ENTRY, GPU, WIDTH, controls=("absent",))

    def test_reject_incompatible_records_before_coalescing(self):
        for architecture in ("", True, 8):
            rows = records()
            for item in rows.values():
                item["arch"] = architecture
            with self.subTest(architecture=architecture), self.assertRaises(ValueError):
                r.screen(rows, ENTRY, GPU, WIDTH)
        for bad in (dict(entry="other"), dict(arch="other"), dict(text="0"*63),
                    dict(library="x"*64), dict(main_offset=-1), dict(main_offset=64),
                    dict(text=None), dict(library=False),
                    dict(main_offset=True), dict(text_bytes=8.0), dict(text_bytes=0),
                    dict(pipeline=dict(GPU, threadgroup_bytes=False)),
                    dict(pipeline=dict(GPU, threadgroup_bytes=-1)),
                    dict(pipeline=dict(GPU, threadgroup_bytes=0, registry_id="other")),
                    dict(pipeline=dict(GPU, threadgroup_bytes=0, simd_width=24)),
                    dict(pipeline=dict(GPU, threadgroup_bytes=0, simd_width=0)),
                    dict(pipeline=dict(GPU, threadgroup_bytes=0, max_threads=64))):
            rows = records()
            rows["copy"] = dict(rows["default"], **bad)
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                r.screen(rows, ENTRY, GPU, WIDTH)


class Select(unittest.TestCase):
    def test_paired_threshold_is_distinct_from_best_capped_median(self):
        rows = records()
        rows["wide"] = record("wide", ceiling=GPU["max_threads"])
        # Tight has the fastest median, but ties the baseline in two pairs.
        times = {"tight": [1, 1]*2 + [1, 19]*2, "wide": [8, 9]*3 + [12, 13]}
        report = r.select(rows, sweeps(rows, times), ENTRY, GPU, WIDTH)
        self.assertEqual(report["pair_wins"], {"default": 0, "tight": 2, "wide": 3})
        self.assertEqual(report["medians_ns"], {"default": 10, "tight": 1, "wide": 9})
        self.assertEqual((report["winner"], report["best_capped"]), ("wide", "tight"))
        self.assertEqual(report["library"], rows["wide"]["library"])
        self.assertEqual(report["checks"], [f"result-{i}" for i in range(8)])
        self.assertEqual(report["orders"], [list(row) for row in sweeps(rows)])

    def test_tie_and_insufficient_pair_wins_keep_default(self):
        rows = records()
        for times in ([9, 10]*3 + [10, 10], [9, 9]*2 + [9, 11]*2):
            result = r.select(rows, sweeps(rows, {"tight": times}), ENTRY, GPU, WIDTH)
            self.assertEqual(result["winner"], "default")
            self.assertEqual(result["best_capped"], "tight")

    def test_diagnostic_controls_are_checked_and_never_win(self):
        rows = records()
        rows["tight"]["analysis"]["unsupported"] = "unknown opcode"
        rows["scratch"] = record("scratch")
        rows["scratch"]["pipeline"]["threadgroup_bytes"] = 128
        rows["alias"] = record("alias", text="default")
        controls = ("tight", "scratch", "alias")
        data = list(sweeps(rows, {k: [1]*8 for k in controls}))
        report = r.select(rows, data, ENTRY, GPU, WIDTH, controls=controls)
        self.assertEqual(report["winner"], "default")
        self.assertIsNone(report["best_capped"])
        self.assertEqual(set(report["excluded"]), set(controls))
        self.assertEqual(set(report["measured"]), set(rows))
        self.assertEqual(report["pair_wins"], {"default": 0})
        data[-1]["scratch"] = (1, "wrong")
        with self.assertRaises(ValueError):
            r.select(rows, data, ENTRY, GPU, WIDTH, controls=controls)

    def test_reject_unpaired_output_mismatches_and_invalid_times(self):
        rows = records()
        data = list(sweeps(rows))
        for bad in ([], data[:2], data[:5], [data[0], data[0], *data[2:]],
                    [{"default": data[0]["default"]}, *data[1:]],
                    [dict(data[0], extra=(10, "result-0")), *data[1:]]):
            with self.assertRaises(ValueError):
                r.select(rows, bad, ENTRY, GPU, WIDTH)
        for name, value in (("default", (10, "")), ("default", (10, None)),
                            ("tight", (10, "bad")), ("tight", (0, "result-0")),
                            ("tight", (-1, "result-0")), ("tight", (True, "result-0")),
                            ("tight", (1.0, "result-0"))):
            bad = dict(data[0])
            bad[name] = value
            with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                r.select(rows, [bad, *data[1:]], ENTRY, GPU, WIDTH)


class Train(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.rows = records()
        self.rows["failed"] = record("failed")
        self.rows["failed"]["analysis"] = {"unsupported": "unknown opcode"}
        self.paths = {k: Path(tmp.name)/(k+".metallib") for k in self.rows}
        for key, path in self.paths.items():
            path.write_text(key)

    def test_only_pass_measured_artifacts_and_return_checked_winner(self):
        def measure(paths):
            self.assertEqual(list(paths), ["default", "tight"])
            return sweeps(paths, {"tight": [8]*8})
        path, report = r.train(self.rows, self.paths, ENTRY, GPU, WIDTH, measure)
        self.assertEqual(path, self.paths["tight"])
        self.assertEqual(report["library"], sha256(path.read_bytes()).hexdigest())
        self.assertEqual(report["excluded"], {"failed": "unknown"})
        self.assertEqual(report["winner"], "tight")

    def test_reject_library_change_before_measurement(self):
        self.paths["tight"].write_text("changed")
        with self.assertRaises(ValueError):
            r.train(self.rows, self.paths, ENTRY, GPU, WIDTH,
                    lambda _: self.fail("stale input reached timing callback"))

    def test_control_generator_survives_both_screens(self):
        def measure(paths):
            self.assertEqual(list(paths), ["default", "tight", "failed"])
            return sweeps(paths, {"tight": [8]*8, "failed": [1]*8})
        path, report = r.train(self.rows, self.paths, ENTRY, GPU, WIDTH, measure,
                               controls=iter(["failed"]))
        self.assertEqual(path, self.paths["tight"])
        self.assertEqual(report["times_ns"]["failed"], [1]*8)
        self.assertNotIn("failed", report["pair_wins"])

    def test_callback_cannot_replace_the_pinned_digest(self):
        def measure(paths):
            paths["tight"].write_bytes(b"changed")
            self.rows["tight"]["library"] = sha256(b"changed").hexdigest()
            return sweeps(paths, {"tight": [8]*8})
        with self.assertRaisesRegex(ValueError, "changed measured library"):
            r.train(self.rows, self.paths, ENTRY, GPU, WIDTH, measure)

    def test_callback_cannot_replace_the_selection_inputs(self):
        gpu = dict(GPU)
        def measure(paths):
            self.rows["tight"]["analysis"]["unsupported"] = "late mutation"
            gpu["registry_id"] = "changed"
            return sweeps(paths, {"tight": [8]*8})
        path, report = r.train(self.rows, self.paths, ENTRY, gpu, WIDTH, measure)
        self.assertEqual(path, self.paths["tight"])
        self.assertEqual(report["device"], GPU)

    def test_check_every_measured_artifact_after_last_sweep(self):
        for target in self.paths:
            def measure(paths):
                self.assertIn("failed", paths)
                yield from sweeps(paths, {"tight": [8]*8, "failed": [1]*8})
                paths[target].write_text("changed")
            with self.subTest(target=target), self.assertRaises(ValueError):
                r.train(self.rows, self.paths, ENTRY, GPU, WIDTH, measure, controls=("failed",))
            self.paths[target].write_text(target)


if __name__ == "__main__":
    unittest.main()
