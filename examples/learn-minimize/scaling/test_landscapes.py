"""Landscape archive checks, independent of the optional COCO environment."""

import gzip
import io
import unittest

import landscapes


def text(path):
    with gzip.open(path, "rt", newline="") as data:
        return data.read()


class LandscapeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.archive = text(landscapes.HERE / "landscapes.csv.gz")
        cls.runs = landscapes.solvers(
            landscapes.load(landscapes.HERE / "landscapes-previous.csv.gz"),
            landscapes.load(landscapes.HERE / "landscapes.csv.gz"))

    def test_archive_counts_charge_every_miss(self):
        rows = {(r[0], r[1], r[2], r[3]): r[4:] for name in landscapes.SETS
                for r in landscapes.summarize(self.runs, name, "family")}
        self.assertEqual(rows["fresh", "all", 90, "previous"],
                         (1296, 197, 433, 612, 778, 885, 943, 970, 326, "326.93", 40, 232))
        self.assertEqual(rows["fresh", "all", 90, "current"],
                         (1296, 247, 475, 692, 870, 944, 999, 1046, 250, "275.48", 37, 242))
        self.assertEqual(rows["fresh", "all", 99, "current"][7:9], (892, 404))
        # No search can do better than chance on the controls.
        for solver in self.runs:
            self.assertLessEqual(rows["tuning", "needle", 90, solver][-5], 1)

    def test_prefix_counts_compare_the_best_cost_at_every_call(self):
        before = [(1, 1.), (4, .5), (900, .1)]
        after = [(1, 1.), (3, .7), (10, .2)]
        # Lower on call 3 and calls 10-899, higher on calls 4-9 and 900-1024.
        self.assertEqual(landscapes.prefixes(before, after), (891, 131))
        counts = landscapes.load(landscapes.HERE / "prefixes.csv.gz", landscapes.read_prefixes)
        self.assertEqual(counts.keys(), landscapes.expected())

    def test_quantiles_use_measured_values(self):
        self.assertEqual(landscapes.quantile([5, 1, 9, 7], .5), 5)
        self.assertEqual(landscapes.quantile(range(1, 11), .9), 9)
        self.assertEqual(landscapes.quantile([3], .5), 3)

    def test_reject_incomplete_or_inconsistent_data(self):
        header, first, *_ = self.archive.splitlines(keepends=True)
        good = "tuning,sphere,u32,2,1,Makoto,1024,1000,9,2,5,9\n"
        self.assertEqual(first.count(","), good.count(","))
        curved = header.rstrip("\n") + ",curve\n"
        for message, head, rows in [
            ("incomplete", header, good),
            ("duplicate", header, good + good),
            ("mismatched", header, good + good.replace("Makoto,1024,1000", "Random,1024,999")),
            ("invalid cost", header, good.replace(",1000,9,", ",1000,1001,")),
            ("invalid cost", header, good.replace(",1024,", ",1025,")),
            ("inconsistent hit", header, good.replace(",2,5,9", ",2,5,")),
            ("inconsistent hit", header, good.replace(",1000,9,", ",1000,11,")),
            ("invalid first hit", header, good.replace(",2,5,9", ",2,5,1025")),
            ("unordered", header, good.replace(",2,5,9", ",2,9,5")),
            ("inconsistent improvements", curved, good.replace(",9\n", ",9,1:1. 2:.5 5:.6 9:.01\n")),
            ("inconsistent improvements", curved, good.replace(",9\n", ",9,1:1. 2:.5 9:.01\n")),
        ]:
            with self.subTest(message=message, rows=rows), \
                    self.assertRaisesRegex(ValueError, message):
                landscapes.read_trials(io.StringIO(head + rows))


if __name__ == "__main__":
    unittest.main()
