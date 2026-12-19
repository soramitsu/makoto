"""Cross-study replay tests without retained timing archives."""
from copy import deepcopy
import unittest

if __package__:
    from . import consistency as c
else:
    import consistency as c


class Consistency(unittest.TestCase):
    def setUp(self):
        self.trials = {}
        for name, n in [*((k, n) for k, (n, _) in c.q.STUDIES.items()), (c.RETEST, 120)]:
            blocks = {}
            for i in (1, 2):
                for run in ("first", "repeat"):
                    for key in c.gate.WORKLOADS:
                        row = c.gate.score([(1, 2, 1, 2)]*n, "chain" if "chain" in key else key)
                        blocks[f"{i}/{run}/{key}"] = dict(row, sha256="synthetic")
            self.trials[name] = dict(blocks=blocks, samples=n)

    def test_one_miss_stays_visible(self):
        trials = deepcopy(self.trials)
        trials[c.RETEST]["blocks"]["2/repeat/retail"]["balanced"] = False
        result = c.analyze(trials)
        self.assertFalse(result["consistent"])
        self.assertEqual(result["standard"]["joint"], 143)
        self.assertEqual(result["workloads"]["retail"]["joint"], 15)
        self.assertNotIn("retail", result["always_passed"])
        self.assertEqual(result["standard"]["misses"], {c.RETEST+"/2/repeat/retail": ["balanced"]})

    def test_long_study_separate(self):
        self.trials["collected-600"]["blocks"]["1/first/retail"]["pooled"] = False
        result = c.analyze(self.trials)
        self.assertEqual(result["studies"]["collected-600"]["joint"], 35)
        self.assertTrue(result["consistent"])
        self.assertEqual(result["standard"]["elapsed_wins"], 144*120)

    def test_incomplete_campaign(self):
        self.trials[c.RETEST]["samples"] = 600
        with self.assertRaisesRegex(ValueError, "comparison shape"):
            c.analyze(self.trials)
        del self.trials[c.RETEST]
        with self.assertRaisesRegex(ValueError, "study inventory"):
            c.analyze(self.trials)


if __name__ == "__main__":
    unittest.main()

