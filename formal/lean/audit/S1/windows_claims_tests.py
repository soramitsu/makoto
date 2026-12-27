"""Track the generator and direct proofs independently, including their overlap."""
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

    def test_matched_question_still_needs_a_direct_proof(self):
        with self.assertRaisesRegex(ValueError, "missing direct proof"):
            claims.account(self.rows, self.compared, ["read", "example"], complete=True)
        rows = claims.account(self.rows, self.compared, ["read", "call", "example"], complete=True)
        self.assertTrue(all(row["direct"] for row in rows))
        self.assertEqual([row["general"] for row in rows], [True, True, False])

    def test_mode_is_separate_from_proof_coverage(self):
        row = dict(self.compared, core="core", refused={}, accepted=False)
        report = dict(packages={"echo": row}, declarations=True)
        self.assertIsNone(claims.comparison_mode(None, "echo", row))
        self.assertIsNone(claims.comparison_mode(report, "echo", row))
        for mode in (False, True):
            observed = dict(report, host_questions=mode)
            self.assertIs(claims.comparison_mode(observed, "echo", row), mode)
            for changed in (dict(row, core="other"), dict(row, matched_ids=["read"]),
                            dict(row, declaration_ids=[]), dict(row, accepted=True)):
                with self.assertRaisesRegex(ValueError, "stale comparison"):
                    claims.comparison_mode(observed, "echo", changed)
        with self.assertRaisesRegex(ValueError, "invalid comparison mode"):
            claims.comparison_mode(dict(report, host_questions=1), "echo", row)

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
