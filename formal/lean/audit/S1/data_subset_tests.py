"""Check the boundary between conditional coverage and validated selections."""

import unittest

import data_subset as subsets


class ReviewedSelection(unittest.TestCase):
    def setUp(self):
        self.bodies = {1: "other", 2: "caller", 7: "assert", 8: "test"}
        self.transcript = {
            "core": "digest",
            "goals": [
                {"item": "test", "kind": "function", "id": "first"},
                {"item": "caller", "kind": "function", "id": "omitted"},
                {"item": "assert", "kind": "lemma", "id": "lemma"},
                {"item": "assert", "kind": "function", "id": "last"},
            ],
        }
        self.line = "gate 2 4 2 0 2 2 10 1 7 8"

    def test_release_order(self):
        row = subsets.count("gate", self.line, self.transcript, self.bodies)
        self.assertEqual(row["released_ids"], ["first", "last"])
        self.assertTrue(row["scalar_certified"])

    def test_unchecked_or_unproved(self):
        for index, value in enumerate(["echo", "1", "5", "3", "1", "1", "1", "5", "0", "1", "2"]):
            fields = self.line.split()
            fields[index] = value
            with self.subTest(field=index), self.assertRaises(ValueError):
                subsets.count("gate", " ".join(fields), self.transcript, self.bodies)

    def test_missing_obligation(self):
        self.transcript["goals"].pop()
        with self.assertRaises(ValueError):
            subsets.count("gate", self.line, self.transcript, self.bodies)

    def test_empty_coverage(self):
        row = subsets.count("crypto", "crypto 0 4 0 0 0 4 0 1", self.transcript, self.bodies)
        self.assertFalse(row["scalar_certified"])
        self.assertFalse(row["released_ids"])

    def test_no_scalar_credit_for_unchecked_rows(self):
        row = subsets.count("mask", "mask 4 4 5 2 4 0 0 1 1 2 7 8", self.transcript, self.bodies)
        self.assertFalse(row["scalar_certified"])
        self.assertEqual(row["additional"], 2)


if __name__ == "__main__":
    unittest.main()
