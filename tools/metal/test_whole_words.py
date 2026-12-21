"""CPU-only whole-word allocation tests, including a small exhaustive oracle."""
from itertools import product
import unittest

if __package__:
    from . import whole_words as ww
else:
    import whole_words as ww


def span(start, end, options, halves=2):
    return dict(definition=start, last_read=end, continuous=options,
                word=40+start, halves=halves)


def brute_force(rows):
    for words in product(*(row["continuous"] for row in rows)):
        if all(words[i] != words[j] or rows[i]["last_read"] <= rows[j]["definition"]
               for j in range(len(rows)) for i in range(j)):
            return {str(row["definition"]): w for row, w in zip(rows, words)}
    return None


class WholeWords(unittest.TestCase):
    def test_empty_and_permutation_invariance(self):
        self.assertEqual(ww.assign([]), {})
        rows = [span(0, 4, [3, 1]), span(1, 4, [1, 3])]
        self.assertEqual(ww.assign(reversed(rows)), {"0": 1, "1": 3})
        self.assertEqual(ww.assign(rows), {"0": 1, "1": 3})
        self.assertEqual(rows[0]["continuous"], [3, 1])

    def test_reuse_at_last_read_and_backtracking(self):
        # Choosing 0 for the first interval blocks the second.
        rows = [span(0, 2, [0, 1]), span(1, 3, [0]), span(2, 4, [1])]
        self.assertEqual(ww.assign(rows, words=2), {"0": 1, "1": 0, "2": 1})
        self.assertEqual(ww.diagnose(rows), dict(fits=True, blocked=[], conflict=[]))

    def test_shared_last_read_needs_two_words_even_for_halves(self):
        rows = [span(0, 3, [0], 1), span(2, 3, [0], 1)]
        self.assertIsNone(ww.assign(rows))
        self.assertEqual(ww.diagnose(rows)["conflict"], [0, 2])

    def test_irreducible_joint_conflict_and_separate_blockers(self):
        # All pairs fit. The long interval needs the same word throughout.
        rows = [span(0, 4, [0, 1]), span(1, 2, [0]), span(2, 3, [1])]
        extras = [span(3, 5, [2]), span(4, 7, []), span(9, 11, [])]
        self.assertIsNone(ww.assign(rows))
        self.assertEqual(ww.diagnose(extras+rows), dict(fits=False, blocked=[4, 9],
                                                       conflict=[0, 1, 2]))
        for i in range(3):
            self.assertIsNotNone(ww.assign(rows[:i]+rows[i+1:]))

    def test_all_three_interval_domains_and_release_times(self):
        choices = [[], [0], [1], [0, 1]]
        for ends in product(range(1, 5), range(2, 5), range(3, 5)):
            for slots in product(choices, repeat=3):
                rows = [span(i, ends[i], slots[i]) for i in range(3)]
                self.assertEqual(ww.assign(rows, 2), brute_force(rows), rows)

    def test_long_and_symmetric_inputs(self):
        self.assertEqual(len(ww.assign(span(i, i+1, [1]) for i in range(1500))), 1500)
        self.assertIsNone(ww.assign([span(i, 21, list(range(20))) for i in range(21)]))

    def test_bad_metadata_is_not_an_infeasible_assignment(self):
        row = span(1, 2, [0])
        for change in (dict(definition=-1), dict(definition=True), dict(last_read=1),
                       dict(last_read=2.0), dict(halves=3), dict(halves=True), dict(word=39),
                       dict(continuous=[False]), dict(continuous=[0, 0]), dict(continuous=[40]),
                       dict(continuous=[-1]), dict(continuous=None)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                ww.assign([dict(row, **change)])
        for rows in (None, [{}], [row, row]):
            with self.assertRaises(ValueError):
                ww.diagnose(rows)
        for words in (0, True, 1.0):
            with self.assertRaises(ValueError):
                ww.assign([], words)


if __name__ == "__main__":
    unittest.main()
