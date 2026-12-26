"""The supplemental claim audit must cover the exact complement of the comparison."""
import unittest

import windows_claims as claims


class Accounting(unittest.TestCase):
    rows = [{"id": key, "goal": "digest-" + key} for key in ("call", "example", "read")]
    compared = {"matched_ids": ["call"], "declaration_ids": ["example"]}

    def test_overlap_preserves_original_order_and_generator_verdict(self):
        items = claims.account(self.rows, self.compared, ["read", "call"])
        self.assertEqual([x["id"] for x in items], ["call", "example", "read"])
        self.assertEqual([x["direct"] for x in items], [True, False, True])
        self.assertEqual([x["general"] for x in items], [True, True, False])
        self.assertEqual([x["goal"] for x in items], [x["goal"] for x in self.rows])

    def test_missing_or_replaced(self):
        for ids in ([], ["example"], ["write"], ["read", "write"]):
            with self.subTest(ids=ids), self.assertRaises(ValueError):
                claims.account(self.rows, self.compared, ids)

    def test_duplicate_in_each_inventory(self):
        for rows, general, direct in (
            (self.rows * 2, self.compared, ["read"]),
            (self.rows, dict(self.compared, matched_ids=["call", "example"]), ["read"]),
            (self.rows, self.compared, ["read", "read"]),
        ):
            with self.subTest(direct=direct), self.assertRaises(ValueError):
                claims.account(rows, general, direct)


if __name__ == "__main__":
    unittest.main()
