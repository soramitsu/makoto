"""Synthetic clock and evidence mutation checks for the projection benchmark."""
from hashlib import sha256
from itertools import pairwise, permutations
import json
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import projection_stats as stats
else:
    import projection_stats as stats


HEADER = "pair,case,order,arm,ns,rows,m,scheduled,collected,waived,p,qualifying,fees"
SUFFIX = "1000000,199782,83800600,79651843,4148757,800218,1599865,10690050"
ARMS = ("old-makoto", "old-rust", "stream-makoto", "stream-rust")


def trace(blocks=8, clock=lambda pair, order, arm: 10):
    lines = [HEADER]
    for pair in range(blocks):
        schedule = ("0132", "1203", "2310", "3021")[pair % 4]
        for order, index in enumerate(schedule):
            arm = ARMS[int(index)]
            lines.append(f"{pair},retail,{order},{arm},{clock(pair, order, arm)},{SUFFIX}")
    return ("\n".join(lines) + "\n").encode("ascii")


class ProjectionStats(unittest.TestCase):
    def setUp(self):
        self.path = Path(self.enterContext(TemporaryDirectory())) / "timings.csv"

    def read(self, raw, pairs=8):
        self.path.write_bytes(raw)
        return stats.analyze(self.path, pairs)

    def test_rotation(self):
        for order in stats.ORDERS:
            self.assertEqual(sorted(order), list(range(4)))
        for positions in zip(*stats.ORDERS, strict=True):
            self.assertEqual(sorted(positions), list(range(4)))
        edges = [edge for order in stats.ORDERS for edge in pairwise(order)]
        self.assertCountEqual(edges, permutations(range(4), 2))

    def test_orientation_and_replay(self):
        old_m, old_r, new_m, new_r = ARMS
        ns = {old_m: 20, old_r: 60, new_m: 10, new_r: 5}
        raw = trace(40, lambda pair, order, arm: ns[arm])
        report = self.read(raw, 40)
        self.assertEqual(report["sha256"], sha256(raw).hexdigest())
        self.assertEqual(report, json.loads(json.dumps(report, allow_nan=False)))
        self.assertEqual(report, stats.analyze(self.path, 40))
        self.assertEqual(report["sums"], list(map(int, SUFFIX.split(",")[1:])))
        wanted = {
            "stream_vs_old_makoto": (old_m, new_m, 2),
            "stream_vs_old_rust": (old_r, new_r, 12),
            "old_makoto_vs_rust": (old_r, old_m, 3),
            "stream_makoto_vs_rust": (new_r, new_m, .5),
        }
        self.assertEqual(report["comparisons"].keys(), wanted.keys())
        for key, (baseline, candidate, ratio) in wanted.items():
            item = report["comparisons"][key]
            self.assertEqual((item["baseline"], item["candidate"]), (baseline, candidate))
            self.assertEqual(item["median_ratio"], ratio)
            self.assertEqual(item["wins"], 40 if ratio > 1 else 0)
            self.assertEqual(item["ties"], 0)
            self.assertEqual(item["interval95"], [ratio, ratio])
            self.assertEqual(item["cycle_interval95"], [ratio, ratio])

    def test_native_control_names(self):
        raw = trace(8, lambda pair, order, arm: 10 if "makoto" in arm else 20)
        old, fresh = self.read(raw), self.read(raw.replace(b"-rust,", b"-reference,"))
        self.assertEqual(list(fresh["comparisons"]), [
            "stream_vs_old_makoto", "stream_vs_old_reference",
            "old_makoto_vs_reference", "stream_makoto_vs_reference"])
        self.assertEqual(fresh["comparisons"]["old_makoto_vs_reference"]["median_ratio"], 2)
        self.assertEqual(old["comparisons"]["old_makoto_vs_rust"]["median_ratio"], 2)
        with self.assertRaises(ValueError):
            self.read(raw.replace(b"-rust,", b"-reference,", 1))

    def test_order_effect(self):
        # The ratio of the two arm medians is 1, yet the paired median
        # differs. The complete rotation cancels this position effect.
        data = self.read(trace(clock=lambda pair, order, arm: 10 << order))
        for arm in ARMS:
            self.assertEqual(data["arms"][arm], {
                "median_ns": 30, "min_ns": 10, "max_ns": 80,
                "by_position_ns": [10, 20, 40, 80],
            })
        item = data["comparisons"]["stream_vs_old_makoto"]
        self.assertEqual(item["by_sequence"], [.125, 2, 8, .5])
        self.assertEqual(item["median_ratio"], 1.25)
        self.assertEqual(item["interval95"], [.125, 8])
        self.assertEqual(item["wins"], 4)
        self.assertEqual(item["cycle_median_ratio"], 1)
        self.assertIsNone(item["cycle_interval95"])

    def test_sign_limits(self):
        # Each observation is distinct. Reverse input to check sorting.
        for n in range(2, 121):
            values = list(range(n, 0, -1))
            ranks = [i for i in range(n // 2)
                     if 40 * sum(comb(n, j) for j in range(i + 1)) <= 2**n]
            observed = stats._interval(values)
            self.assertEqual(observed, [1 + max(ranks), n - max(ranks)] if ranks else None)
        # Ten complete Williams cycles, four blocks of equal ratios per cycle.
        raw = trace(40, lambda i, order, arm: 10 - i // 4 if arm == "old-rust" else 1)
        item = self.read(raw, 40)["comparisons"]["old_makoto_vs_rust"]
        self.assertEqual(item["interval95"], [4, 7])
        self.assertEqual(item["cycle_interval95"], [2, 9])
        self.assertEqual(item["cycle_median_ratio"], 5.5)
        self.assertEqual((item["wins"], item["ties"]), (36, 4))

    def test_exact_close_wins_and_ties(self):
        # Adjacent u64 values can map to the same double.
        raw = trace(120, lambda i, order, arm: 2**64 - 1 - int(arm == "old-makoto"))
        comparisons = self.read(raw, 120)["comparisons"]
        self.assertEqual(comparisons["old_makoto_vs_rust"]["wins"], 120)
        self.assertEqual(comparisons["stream_makoto_vs_rust"]["ties"], 120)

    def test_invalid_counts(self):
        for count in (True, None, "8", 8., 4, 9, 124, -8, 0, 12):
            with self.subTest(count=count), self.assertRaises(ValueError):
                self.read(trace(), count)

    def test_reject_missing_duplicate_reordered_or_extra_rows(self):
        raw = trace()
        lines = raw.splitlines(keepends=True)
        for edited in (
            raw[1:], raw[:-1], raw + b"\n", b"".join(lines[:-4]), raw + lines[-1],
            raw.replace(lines[12], lines[11]), raw.replace(lines[3], b""),
            raw.replace(lines[3] + lines[4], lines[4] + lines[3]),
            raw.replace(b"\n", b"\r\n"), raw + b"x" * 5000,
        ):
            with self.assertRaises(ValueError):
                self.read(edited)

    def test_reject_changed_outputs_and_bad_clocks(self):
        raw = trace()
        first = raw.splitlines()[1]
        fields = first.split(b",")
        changes = [(0, b"00"), (0, b"1"), (1, b"balanced"), (2, b"3"),
                   (3, b"old-rust"), (3, b'"old-makoto"')]
        changes.extend((column, str(int(fields[column]) + 1).encode()) for column in range(5, 13))
        for bad in (b"", b"0", b"01", b"-1", b" 1", b"+1", b"1e3", b"01.0", b"1,0",
                    b"1\x00", b"1\xff", b"9" * 21, str(2**64).encode()):
            changes.append((4, bad))
        for column, changed in changes:
            row = fields.copy()
            row[column] = changed
            with self.subTest(column=column, value=changed), self.assertRaises(ValueError):
                self.read(raw.replace(first, b",".join(row)))


if __name__ == "__main__":
    unittest.main()
