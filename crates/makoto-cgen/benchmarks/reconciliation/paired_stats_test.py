"""Regression checks for the timing diagnostics, including optional saved trials."""
import argparse
from math import comb
from pathlib import Path
import tempfile
import unittest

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
        for name in stats.MIXES:
            for i, order in enumerate(stats.SLICE * 30, 1):
                wall = "10,40" if order == "MR" else "40,10"
                lines.append(f"{name},{i},{order},{wall},10,20")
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
                         ("9999", "0"), ("9999", "-2"), ("9999", "1.2"), ("9999", "2,2")]:
            with self.assertRaises(ValueError):
                self.parse([lines[0], lines[1].replace(old, new), *lines[2:]])

    def test_reciprocal(self):
        ratios = [1, 3, 5, 1] * 15 + [2, 1, 2, 10] * 15
        forward = stats.estimate(ratios, stats.SLICE)
        reverse = stats.estimate([1 / r for r in ratios], stats.SLICE)
        self.assertAlmostEqual(forward["balanced"] * reverse["balanced"], 1)
        for a, b in zip(forward["interval95"], reversed(reverse["interval95"])):
            self.assertAlmostEqual(a * b, 1)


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
