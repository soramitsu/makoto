"""Negative controls for typed receipt accounting. No source export needed."""
from pathlib import Path
import runpy
import unittest

gate = runpy.run_path(str(Path(__file__).resolve().parents[1] / "check-services-json-receipt.py"))
Case = gate["Case"]
compare = gate["compare"]


class ReceiptReplies(unittest.TestCase):
    def setUp(self):
        self.rows = [
            Case("valid", b'{"payload":{ }}', b"{ }"),
            Case("duplicate", b'{"x":1,"x":2}', error=15),
            Case("range", b'{"x":9007199254740992}', b'{"x":9007199254740992}', 13),
        ]
        self.reference = ["ok 7b7d", "read", "range"]
        self.native = ["write ok 7b7d ICLVs", "err 15 7", "write err 13 5"]

    def test_all_expected_outcomes(self):
        counts, report = compare(self.rows, self.reference, self.native)
        self.assertEqual(counts, {"written": 1, "read": 1, "range": 1})
        self.assertEqual([row["label"] for row in report], ["valid", "duplicate", "range"])

    def test_reader_and_writer_failures_are_distinct(self):
        for index, replacement in [(1, "write err 15 7"), (1, "err 19 7"),
                                   (1, "err 15 99"), (1, "err 15 -1"),
                                   (2, "err 13 5"), (2, "write err 14 5")]:
            changed = self.native.copy()
            changed[index] = replacement
            with self.subTest(replacement=replacement), self.assertRaises(RuntimeError):
                compare(self.rows, self.reference, changed)
        with self.assertRaises(RuntimeError):
            compare(self.rows, [self.reference[0], "range", "read"], self.native)

    def test_output_and_validation_flags(self):
        for row in ("write ok 7b7d ICLVS", "write ok 7b7d ICLs",
                    "write ok 5b5d ICLVs", "write ok 7b7d ICLVs junk"):
            with self.subTest(row=row), self.assertRaises(RuntimeError):
                compare(self.rows, self.reference, [row, *self.native[1:]])
        with self.assertRaises(RuntimeError):
            compare(self.rows, ["ok 5b5d", *self.reference[1:]], ["write ok 5b5d ICLVs", *self.native[1:]])

    def test_inventory_and_source_pin(self):
        for rows in [[], self.rows[:2], [self.rows[0]] * 3]:
            with self.assertRaises(RuntimeError):
                compare(rows, self.reference, self.native)
        with self.assertRaises(RuntimeError):
            compare(self.rows, self.reference, self.native + ["err 15 0"])
        with self.assertRaises(RuntimeError):
            list(gate["cases"](b"{}"))


if __name__ == "__main__":
    unittest.main()
