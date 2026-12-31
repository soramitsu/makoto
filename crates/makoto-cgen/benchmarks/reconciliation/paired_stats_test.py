"""Regression checks for the timing diagnostics, including optional saved trials."""
import argparse
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import adaptive_checks
import delta_runs
import mixes
import paired_stats as stats


class Timings(unittest.TestCase):
    def parse(self, lines, samples=120):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "trials.csv"
            path.write_text("\n".join(lines) + "\n", encoding="ascii")
            return stats.analyze(path, samples)

    def test_sign_limits(self):
        for width, n, k in [(4, 30, 7), (6, 20, 3)]:
            self.assertEqual(stats.central_rank(n, width), k)
            tail = sum(comb(n, i) for i in range(k + 1))
            self.assertLessEqual(40 * width * tail, 2 ** n)
            self.assertGreater(40 * width * (tail + comb(n, k + 1)), 2 ** n)
            values = [r for r in range(1, n + 1) for _ in range(width)]
            orders = stats.CHAIN if width == 6 else stats.SLICE
            lo, hi = stats.estimate(values, orders)["interval95"]
            self.assertAlmostEqual(lo, 1 + k)
            self.assertAlmostEqual(hi, n - k)

    def test_slices(self):
        lines = [stats.MIX_HEADER]
        for j, name in enumerate(stats.MIXES, 1):
            for i, order in enumerate(stats.SLICE * 30, 1):
                a, b = (10 * j, 40 * j) if order == "MR" else (40 * j, 10 * j)
                lines.append(f"{name},{i},{order},{a},{b},{10*j},{20*j}")
        result = self.parse(lines)
        self.assertEqual(list(result), stats.MIXES)
        for item in result.values():
            self.assertEqual(item["over_twice_cpu"], 60)
            self.assertAlmostEqual(item["wall"]["balanced"], 1)
            self.assertAlmostEqual(item["wall"]["makoto_first"], 4)
            self.assertAlmostEqual(item["wall"]["rust_first"], .25)
            self.assertAlmostEqual(item["cpu"]["balanced"], 2)
        for bad in [lines[:-4], lines + [lines[1]], lines[1:], lines[0:1] + lines[121:]]:
            with self.assertRaises(ValueError):
                self.parse(bad)

    def test_native_headers_use_the_same_schedules(self):
        chain = [f"{i},{order},1000000," + ",".join(["10", "20", "30"] * 2)
                 for i, order in enumerate(stats.CHAIN * 2, 1)]
        old, fresh = (self.parse([header, *chain], 12) for header in (stats.CHAIN_HEADER, stats.NATIVE_CHAIN))
        self.assertEqual(old, fresh)
        self.assertAlmostEqual(fresh["chain"]["wall"]["balanced"], 2)
        def seeds(*names):
            return [f"{name},{i},{order},{j + 10},{j + 20},10,20" for j, name in enumerate(names)
                    for i, order in enumerate(stats.SLICE, 1)]
        rows = seeds("retail,7", "carry,7", "retail,8")
        self.assertEqual(list(self.parse([stats.NATIVE_SEED, *rows], 4)), ["retail/7", "carry/7", "retail/8"])
        for bad in [rows[:-1], rows + rows[:4], seeds("other,7"), seeds("retail,x"), [],
                    [rows[1], rows[0], *rows[2:]]]:
            with self.assertRaises(ValueError):
                self.parse([stats.NATIVE_SEED, *bad], 4)

    def test_chain_medians_use_the_six_actual_execution_orders(self):
        pairs = [(i, 8) for i in range(1, 13)]
        report = adaptive_checks.chain_stats(pairs)
        self.assertEqual(report["by_order"], {
            "MCR": 4 / 8, "CRM": 5 / 8, "RMC": 6 / 8,
            "MRC": 7 / 8, "RCM": 8 / 8, "CMR": 9 / 8,
        })
        self.assertEqual((report["paired_median"], report["wins"]), (6.5 / 8, 7))
        for incomplete in [[], pairs[:-1]]:
            with self.assertRaises(ValueError):
                adaptive_checks.chain_stats(incomplete)

    def test_chain(self):
        # Rust columns are C, while R is the separate Rust receipts port.
        lines = [stats.CHAIN_HEADER]
        for i, order in enumerate(stats.CHAIN * 20, 1):
            wall = "10,20" if order.index("M") < order.index("C") else "20,10"
            lines.append(f"{i},{order},1000000,{wall},9999,20,10,999")
        report = self.parse(lines)["chain"]
        self.assertEqual(report["over_twice_cpu"], 0)
        self.assertAlmostEqual(report["wall"]["balanced"], 1)
        self.assertAlmostEqual(report["wall"]["makoto_first"], 2)
        self.assertAlmostEqual(report["wall"]["rust_first"], .5)
        self.assertAlmostEqual(report["cpu"]["balanced"], .5)
        short = self.parse(lines[:7], 6)
        self.assertIsNone(short["chain"]["wall"]["interval95"])
        self.assertIn("—", stats.markdown({"trial": short}))
        for old, new in [("1,MCR", "2,MCR"), ("MCR", "CMR"), ("1000000", "999999"),
                         ("9999", "0"), ("9999", "-2"), ("9999", "1.2"), ("9999", "2,2"),
                         ("9999", str(1 << 53))]:
            with self.assertRaises(ValueError):
                self.parse([lines[0], lines[1].replace(old, new), *lines[2:]])

    def test_reciprocal(self):
        ratios = [1, 3, 5, 1] * 15 + [2, 1, 2, 10] * 15
        forward = stats.estimate(ratios, stats.SLICE)
        reverse = stats.estimate([1 / r for r in ratios], stats.SLICE)
        self.assertAlmostEqual(forward["balanced"] * reverse["balanced"], 1)
        for a, b in zip(forward["interval95"], reversed(reverse["interval95"])):
            self.assertAlmostEqual(a * b, 1)


class TrialEvidence(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.trials = self.root / "trials.csv"
        self.samples = 12  # Complete rotations for both the chain and the slices.
        prefix = self.root / "prefixes.csv"
        prefix.write_bytes(b"synthetic totals\n")
        self.enterContext(patch.object(mixes, "PREFIXES", mixes.digest(prefix)))
        (self.root / "measurement.log").write_text("".join(
            f"{name} 12 pairs, 16 batches per arm, all snapshots agree\n"
            for name in stats.MIXES), encoding="ascii")

    def slices(self):
        # Every mix has the same ratios. Durations, not ratios, identify a block.
        lines = [stats.MIX_HEADER]
        for j, mix in enumerate(stats.MIXES):
            for i, order in enumerate(stats.SLICE * 3, 1):
                t = 100 * (j + 1) + i
                lines.append(f"{mix},{i},{order},{t},{2 * t},{3 * t},{4 * t}")
        return ("\n".join(lines) + "\n").encode("ascii")

    def chain(self, base, third):
        lines = [stats.CHAIN_HEADER]
        for i, order in enumerate(stats.CHAIN * 2, 1):
            t = base + i
            lines.append(f"{i},{order},1000000,{t},{2 * t},{third},{3 * t},{4 * t},{third}")
        return ("\n".join(lines) + "\n").encode("ascii")

    def test_only_the_archived_controls_are_known(self):
        original = self.root / "selfcheck.rs"
        original.write_bytes(b"archived")
        with self.assertRaisesRegex(ValueError, "different Rust reference"):
            mixes.known_reference(self.root)
        with patch.dict(mixes.SOURCES, {"selfcheck.rs": mixes.digest(original)}):
            for reference in (mixes.MATCHED, mixes.HEADROOM, *delta_runs.REFERENCES.values()):
                mixes.known_reference(self.root, reference)
            for reference in ("", mixes.digest(original), mixes.MIX_DRIVER):
                with self.assertRaisesRegex(ValueError, "changed Rust comparison"):
                    mixes.known_reference(self.root, reference)

    def test_matched_rejects_a_different_rust_loop(self):
        self.trials.write_bytes(self.chain(100, 70))
        primary = (mixes.ORIGINAL, b"expected", {"samples": self.samples})
        with patch.object(delta_runs, "primary", return_value=primary), \
             patch.object(delta_runs.room_chain, "check", return_value={}), \
             patch.object(delta_runs.grouped_runs, "rust_body",
                          return_value=delta_runs.CHAIN_CODE["difference"]), \
             self.assertRaisesRegex(ValueError, "changed matched Rust chain"):
            delta_runs.matched(self.root, self.root / "other")

    def test_relabelled_workload_cannot_replace_a_loss(self):
        rows = self.slices().splitlines(keepends=True)
        for i in range(1, self.samples + 1):
            fields = rows[i].split(b",")
            fields[3], fields[4] = fields[4], fields[3]
            rows[i] = b",".join(fields)
        self.trials.write_bytes(b"".join(rows))
        report = mixes.summarize(self.root, self.samples)
        self.assertEqual(mixes.slower_profiles(report, self.samples), ["retail"])
        for i in range(1, self.samples + 1):
            rows[i] = rows[i + self.samples].replace(b"balanced,", b"retail,")
        self.trials.write_bytes(b"".join(rows))
        with self.assertRaisesRegex(ValueError, "repeated timing block"):
            mixes.summarize(self.root, self.samples)
        with self.assertRaisesRegex(ValueError, "repeated timing block"):
            stats.analyze(self.trials)

    def test_archived_chain_cannot_reuse_competing_clocks(self):
        # Even with a new file digest, changing just the receipts arm does
        # not constitute a second measurement of the two column arms.
        for folder, third in (("grouped-run", 70), ("comparisons/headroom/chain/first", 90)):
            path = self.root / folder
            path.mkdir(parents=True)
            raw = self.chain(100, third)
            (path / "trials.csv").write_bytes(raw)
            (path / "manifest.json").write_text(json.dumps({
                "samples": self.samples, "files": {"trials.csv": sha256(raw).hexdigest()}
            }))
        with self.assertRaisesRegex(ValueError, "repeated timing block"):
            stats.archive(self.root)

    def test_chain_and_slices_share_the_same_clock_identity(self):
        seen = set()
        self.trials.write_bytes(self.chain(200, 90))
        stats.read_blocks(self.trials, self.samples, seen=seen)
        self.trials.write_bytes(self.slices())
        with self.assertRaisesRegex(ValueError, "repeated timing block for balanced"):
            mixes.summarize(self.root, self.samples, seen=seen)
        # Rejecting the file must leave the set unchanged. One genuinely
        # different time is enough to distinguish two complete blocks.
        self.trials.write_bytes(self.slices().replace(b",804\n", b",805\n", 1))
        mixes.summarize(self.root, self.samples, seen=seen)
        self.assertEqual(len(seen), 8)

    def test_raw_clock_format_and_limits(self):
        raw = self.slices()
        first = raw.splitlines()[1]
        typical = first.split(b",")
        for column in range(3, 7):
            for bad in (b"", b"-1", b"0", b"+10", b"1_0", b"01", b" 10", b'"10"',
                        str(2**64).encode(), b"9" * 21, b"9" * 500, "١".encode()):
                changed = typical.copy()
                changed[column] = bad
                self.trials.write_bytes(raw.replace(first, b",".join(changed)))
                with self.subTest(column=column, value=bad), self.assertRaises(ValueError):
                    mixes.summarize(self.root, self.samples)
        for bad in (raw[:-1], raw.replace(b"\n", b"\r\n"), self.chain(100, 90)):
            self.trials.write_bytes(bad)
            with self.assertRaises(ValueError):
                mixes.summarize(self.root, self.samples)
        limit = 2**64 - 1
        self.trials.write_bytes(raw.replace(b",101,", f",{limit},".encode(), 1))
        report = mixes.summarize(self.root, self.samples)
        self.assertEqual(report["retail"]["wall"]["wins"], 11)


def check_grouped(root):
    """Protect against accidentally reporting the receipts arm or inverting a ratio."""
    runs = stats.archive(root)
    if len(runs) != 13 or sum(map(len, runs.values())) != 49:
        raise ValueError("incomplete comparison")
    for key, name, speed, delayed in [
        ("original/primary", "chain", 1.3592, 1),
        ("difference/first/chain", "chain", 1.0223, 38),
        ("difference/repeat/chain", "chain", 1.0172, 19),
        ("difference/first/slices", "maintenance95", 0.9323, 39),
        ("difference/repeat/slices", "carry", 0.7920, 101),
    ]:
        record = runs[key][name]
        actual = round(record["wall"]["balanced"], 4), record["over_twice_cpu"]
        if actual != (speed, delayed):
            raise ValueError(f"unexpected grouped trial {key} {name} {actual}")
    print("Checked 13 grouped trial files and 49 timing comparisons")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="the retained 7f2d9dfc-grouped archive")
    args, rest = parser.parse_known_args()
    if not unittest.main(argv=[__file__, *rest], exit=False).result.wasSuccessful():
        raise SystemExit(1)
    if args.archive:
        check_grouped(args.archive)
