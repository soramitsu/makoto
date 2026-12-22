"""Integer benchmark checks, independent of the optional COCO environment."""

import gzip
import io
import unittest

import ranges


class RangeTests(unittest.TestCase):
    def test_archive_counts_last_call_hits_and_charges_misses(self):
        with gzip.open(ranges.ARCHIVE, "rt", newline="") as data:
            trials = ranges.read_trials(data)
        self.assertEqual(len(trials), 14976)
        self.assertEqual(trials["needle", "8", 18, "Random", 90], (256, 256, 0))
        self.assertEqual(trials["needle", "128", 18, "Makoto", 90], (256, None, 1))
        report = {row[:4]: row[4:] for row in ranges.summarize(trials)}
        self.assertEqual(report["needle", "128", 90, "Makoto"], (64, 0, 0, 0, 64, "256.00"))
        self.assertEqual(report["all", "all", 90, "Makoto"], (2496, 771, 1371, 1668, 828, "113.46"))

    def test_reject_incomplete_or_inconsistent_data(self):
        with gzip.open(ranges.ARCHIVE, "rt", newline="") as data:
            header = next(data)
        initial = 2**128 - 1
        ceiling = initial // 2
        prefix = f"distance,128,1,Makoto,50,{initial},"
        good = f"{prefix}{ceiling},256,2,2,{ceiling}\n"
        for message, rows in [
            ("incomplete", good),
            ("duplicate", good + good),
            ("invalid cost", f"{prefix}{ceiling + 1},256,2,2,{ceiling}\n"),
            ("first hit", f"{prefix}{ceiling},256,256,,{ceiling}\n"),
            ("first hit", f"{prefix}{ceiling},256,255,,{initial}\n"),
        ]:
            with self.subTest(message=message, rows=rows), self.assertRaisesRegex(ValueError, message):
                ranges.read_trials(io.StringIO(header + rows))


if __name__ == "__main__":
    unittest.main()
