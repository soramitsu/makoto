"""Exercise the joint timing gate using only synthetic clocks and temporary files."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import order_gate as gate
import paired_stats as stats

matched = gate.matched


class Scores(unittest.TestCase):
    def test_pooled_win_masks_one_slow_position(self):
        # Positions 0 and 3 both run Makoto first. Their medians differ.
        rows = [(1, 2, 1, 2)]*3 + [(16, 1, 1, 2)]
        result = gate.score(rows*30, "retail")
        self.assertEqual((result["wins"], result["ratio"]), (90, .5))
        self.assertTrue(result["pooled"])
        self.assertFalse(result["balanced"])
        self.assertTrue(result["cpu_balanced"])
        self.assertAlmostEqual(result["diagnostic"]["wall"]["balanced"], .5**.25)
        self.assertEqual(result["diagnostic"]["over_twice_cpu"], 30)

    def test_even_slots_use_log_medians(self):
        # One slot has middle speedups 1 and 4, so its log median gives 2.
        rows = [(1, 1, 1, 1)]*60 + ([(1, 4, 1, 1)] + [(1, 1, 1, 1)]*3)*15
        result = gate.score(rows, "balanced")
        self.assertAlmostEqual(result["diagnostic"]["wall"]["balanced"], 2**.25)
        self.assertTrue(result["balanced"])
        self.assertFalse(result["pooled"])
        self.assertFalse(result["cpu_balanced"])

    def test_chain_requires_strict_majority_and_uses_six_positions(self):
        rows = ([(1, 2, 1, 1)]*3 + [(1, 1, 1, 1)]*3)*100
        result = gate.score(rows, "chain")
        self.assertEqual((result["wins"], result["ratio"]), (300, .75))
        self.assertFalse(result["pooled"])
        self.assertEqual(result["diagnostic"]["orders"], stats.CHAIN)
        self.assertAlmostEqual(result["diagnostic"]["wall"]["balanced"], 2**.5)
        rows[-1] = (1, 2, 1, 1)
        self.assertTrue(gate.score(rows, "chain")["pooled"])

    def test_exact_tie_never_passes(self):
        result = gate.score([(1, 1, 1, 1)]*120, "mismatch")
        self.assertEqual(result["diagnostic"]["wall"]["balanced"], 1)
        self.assertFalse(result["balanced"])
        self.assertFalse(result["pooled"])


class Replay(unittest.TestCase):
    """Write synthetic studies. Keep the block reader, manifests and reports.

    The separate chain reader is a compiled program with its own tests. Its
    stub binds each report to the exact trial bytes.
    """

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.one, self.two = (Path(tmp.name)/name for name in ("first", "second"))
        self.serial = 0
        self.miss = False
        for obj, name, value in [
                (matched, "boundaries", lambda root, build: {}),
                (matched, "image", lambda folder, build: matched.mixes.digest(folder/"measure")),
                (matched.mixes, "PREFIXES", sha256(b"").hexdigest()),
                (matched, "check_timing", lambda folder, info: {
                    "samples": info["samples"], "trials": matched.mixes.digest(folder/"trials.csv")})]:
            mock = patch.object(obj, name, value)
            mock.start()
            self.addCleanup(mock.stop)

    def emit(self, cwd, n):
        """Generate unique clock tuples, including a distinct receipts arm."""
        chain = cwd.name != "slices"
        rows = [stats.CHAIN_HEADER if chain else stats.MIX_HEADER]
        orders = stats.CHAIN if chain else stats.SLICE
        for mix in (["chain"] if chain else stats.MIXES):
            self.serial += 1
            for i in range(n):
                t = self.serial * 1000 + i // gate.STANDARD
                order = orders[i % len(orders)]
                if chain:
                    rows.append(f"{i+1},{order},1000000,{t},{2*t},1,{t},{2*t},1")
                else:
                    slow = self.miss and self.serial == 1 and i % 4 == 3
                    m, r = (16*t, t) if slow else (t, 2*t)
                    rows.append(f"{mix},{i+1},{order},{m},{r},{t},{2*t}")
        csv = ("\n".join(rows)+"\n").encode("ascii")
        (cwd/"trials.csv").write_bytes(csv)
        output = b"fixture\n"
        if not chain:
            (cwd/"prefixes.csv").write_bytes(b"")
            output = "".join(f"{mix} {n} pairs, 16 batches per arm, all snapshots agree\n"
                             for mix in stats.MIXES).encode("ascii")
        (cwd/"measurement.log").write_bytes(output)

    def trial(self, folder, image, samples):
        folder.mkdir()
        self.emit(folder, samples)
        info = dict(format=1, samples=samples, thread_cpu=True, image=image,
                    files=matched.room_chain.files(folder, ("trials.csv", "measurement.log")), exit=0)
        matched.mixes.write(folder/"manifest.json", info)
        read = matched.mixes.summarize if folder.name == "slices" else matched.check_timing
        matched.mixes.write(folder/"report.json", read(folder, samples if folder.name == "slices" else info))

    def build(self, root, samples=120):
        for driver in ("slices", "chain"):
            path = root/driver
            path.mkdir(parents=True)
            (path/"measure").write_text(root.name+driver)
        for run in matched.room_chain.RUNS:
            (root/run).mkdir()
            for label, driver in (("slices", "slices"), ("chain_first", "chain"), ("chain_repeat", "chain")):
                self.trial(root/run/label, matched.mixes.digest(root/driver/"measure"), samples)

    def test_long_study_passes(self):
        self.build(self.one, 600)
        self.build(self.two, 600)
        prior = set()
        result = gate.replay(self.one, self.two, 600, prior_windows=prior)
        self.assertEqual(len(prior), 180)
        occupied = {next(iter(prior))}
        with self.assertRaisesRegex(ValueError, "reused 120-pair window"):
            gate.replay(self.one, self.two, 600, prior_windows=occupied)
        self.assertEqual(len(occupied), 1)
        self.assertEqual(result["passed"], dict(pooled=36, balanced=36, cpu_balanced=36))
        self.assertEqual((result["joint"], result["pairs"], result["elapsed_wins"]), (36, 21600, 21600))
        self.assertEqual(result["windows_120"], [dict(pooled=36, balanced=36, joint=36)] * 5)
        self.assertEqual(len({entry["sha256"] for entry in result["blocks"].values()}), 36)
        self.assertEqual(result["blocks"]["2/repeat/chain_repeat"]["diagnostic"]["orders"], stats.CHAIN)
        with self.assertRaisesRegex(ValueError, "changed measurement"):
            gate.replay(self.one, self.two)

    def test_cli_prints_miss_before_exiting_two(self):
        self.miss = True
        self.build(self.one)
        self.build(self.two)
        args = ["order_gate.py", str(self.one), str(self.two)]
        with patch("sys.argv", args + ["--require-faster"]), redirect_stdout(StringIO()) as out:
            with self.assertRaises(SystemExit) as raised:
                gate.main()
        self.assertEqual(raised.exception.code, 2)
        record = json.loads(out.getvalue())
        self.assertEqual(record["passed"], dict(pooled=36, balanced=35, cpu_balanced=36))
        self.assertEqual(record["joint"], 35)
        self.assertFalse(record["blocks"]["1/first/retail"]["balanced"])
        with patch("sys.argv", args), redirect_stdout(StringIO()) as out:
            gate.main()
        self.assertEqual(json.loads(out.getvalue()), record)

    def test_manifest_types_and_mixed_sample_counts(self):
        self.build(self.one)
        self.build(self.two, 600)
        with self.assertRaisesRegex(ValueError, "changed measurement"):
            gate.replay(self.one, self.two)
        path = self.one/"first/slices/manifest.json"
        info = json.loads(path.read_bytes())
        for key, value in [("format", True), ("samples", 120.0), ("exit", False), ("exit", 0.0)]:
            with self.subTest(field=key, value=value), self.assertRaisesRegex(ValueError, "changed measurement"):
                path.write_text(json.dumps({**info, key: value}))
                matched.replay(self.one)

    def test_reject_reused_clock_blocks(self):
        self.build(self.one)
        with self.assertRaisesRegex(ValueError, "repeated timing block"):
            gate.replay(self.one, self.one)

    def test_unsupported_sizes(self):
        for n in (False, -1, 0, 60, 120.0, "600", 601):
            with self.subTest(samples=n), self.assertRaisesRegex(ValueError, "unsupported study size"):
                gate.replay(self.one, self.two, n)

    def test_score_uses_the_verified_tuple(self):
        self.build(self.one)
        self.build(self.two)
        original = matched.replay

        def remove_files_after_check(root, *args, **kwargs):
            result = original(root, *args, **kwargs)
            for path in root.glob("*/*/trials.csv"):
                path.unlink()
            return result

        with patch.object(matched, "replay", remove_files_after_check):
            self.assertEqual(gate.replay(self.one, self.two)["joint"], 36)

    def test_changed_input_during_validation(self):
        self.build(self.one)
        files = matched.room_chain.files

        def change_equal_ratio(folder, names):
            result = files(folder, names)
            path = folder/"trials.csv"
            data = path.read_bytes()
            path.write_bytes(data.replace(b"1000,2000", b"2000,4000", 1))
            return result

        with patch.object(matched.room_chain, "files", change_equal_ratio):
            with self.assertRaisesRegex(ValueError, "parsed trials differ from manifest"):
                matched.replay(self.one)


if __name__ == "__main__":
    unittest.main()
