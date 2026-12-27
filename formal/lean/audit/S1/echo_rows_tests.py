"""Fail closed when the generated terms and the released context disagree."""

import unittest

import echo_rows as rows


class ParserRows(unittest.TestCase):
    def setUp(self):
        self.one = ["v 0 .MathInt", "h (.prop true)", "c (.prop true)"]
        self.lines = self.one * 40

    def test_incomplete_or_extra_row(self):
        for change in [self.lines[:-3], self.lines + self.one, self.lines + self.one[:1]]:
            with self.assertRaises(ValueError):
                rows.candidates(change)

    def test_duplicate_or_unknown_binder(self):
        for bad in ["v 0 .Bool", "v 2 .Unknown"]:
            with self.assertRaises(ValueError):
                rows.candidates([bad, *self.lines])

    def test_unsupported_expression(self):
        for bad in ["h ?", "x (.prop true)", "h (.bin ? .nil .nil)"]:
            with self.assertRaises(ValueError):
                rows.candidates([bad, *self.lines])

    def test_unmatched_release(self):
        table = rows.candidates(self.lines)
        with self.assertRaises(ValueError):
            rows.tables(table, [])

    def test_changed_carrier_or_context(self):
        table = rows.candidates(self.lines)
        for raw in [
            "∀ (v : Bool),\n  (h1 : True) →\n  True",
            "∀ (v : Int),\n  (h2 : True) →\n  True",
            "∀ (v : Int),\n  True",
        ]:
            with self.assertRaises(ValueError):
                rows.tables(table, [{"raw": raw}] * 40)


if __name__ == "__main__":
    unittest.main()
