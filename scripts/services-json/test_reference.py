"""Exercise comparison failures without either service checkout."""
from hashlib import sha256
from pathlib import Path
import runpy
import unittest

compare = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                             "check-services-json.py"))["compare"]


class WriterReplies(unittest.TestCase):
    def setUp(self):
        self.docs = [("integer", b"1"), ("truncated", b"[")]
        self.reference = ["ok 31 31 31", "err"]
        self.native = ["ok", "ok 31 ICLVS", "ok 31 ICLVS"] + ["err 3 1"] * 3

    def test_parse_and_emit(self):
        counts, differences = compare(self.docs, self.reference, self.native)
        self.assertEqual(differences, [])
        for mode in ("parse", "kasumi", "receipt", "audit"):
            self.assertEqual(counts[mode], {"agree": 1, "both_refuse": 1})

    def test_differences_identify_both_input_and_output(self):
        doc = b'{"x":1,"x":2}'
        result = b'{"x":2}'
        outputs = ["ok " + " ".join([result.hex()] * 3)]
        _, rows = compare([("repeat", doc)], outputs, ["ok", "err 15 7", "err 15 7"])
        self.assertEqual([r["mode"] for r in rows], ["kasumi", "receipt", "audit"])
        for row in rows:
            self.assertEqual((row["index"], row["reason"], row["offset"]), (0, "duplicate", 7))
            self.assertEqual(row["input_sha256"], sha256(doc).hexdigest())
            self.assertEqual(row["rust_sha256"], sha256(result).hexdigest())

    def test_inventory(self):
        for rows, other in ((self.reference, self.native), (self.native, self.reference)):
            for changed in (rows[:-1], rows + rows[-1:]):
                with self.assertRaisesRegex(RuntimeError, "wrong response count"):
                    if rows is self.reference:
                        compare(self.docs, changed, other)
                    else:
                        compare(self.docs, other, changed)

    def test_changed_replies(self):
        for replacement in ("ok 31 31", "ok 3 31 31", "ok 31 32 31", "ok 31 31 32", "err"):
            with self.subTest(reference=replacement), self.assertRaises(RuntimeError):
                compare(self.docs, [replacement, "err"], self.native)
        for index, replacement in ((0, "err 3 0"), (0, "ok 31"), (1, "ok 31 ICLVs"),
                                   (1, "ok 31 ICL"), (2, "ok 32 ICLVs"), (3, "err 13 1"),
                                   (4, "err 19 0"), (5, "err 3 2"), (5, "err 03 1")):
            with self.subTest(native=replacement), self.assertRaises(RuntimeError):
                rows = self.native.copy()
                rows[index] = replacement
                compare(self.docs, self.reference, rows)


if __name__ == "__main__":
    unittest.main()
