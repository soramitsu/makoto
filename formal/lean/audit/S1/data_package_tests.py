"""Test the optional binding to the Windows zip without requiring a build."""
from io import BytesIO
import json
import unittest
from zipfile import ZipFile

import data_package as package


class Reader(unittest.TestCase):
    def test_exact_core(self):
        text = (package.HERE / "EscapeComplete.lean").read_text(encoding="utf-8")
        inputs = {"EscapeComplete": text}
        raw = package.literal(text, "core")
        self.assertEqual(json.loads(raw)["package"], "escape")
        self.assertEqual(package.compare_reader(inputs, raw), package.cert.identity.tagged("core", raw))
        for change in (raw[:-1], raw + b"\n", raw.replace(b"escape", b"other")):
            with self.assertRaisesRegex(ValueError, "different escape Core"):
                package.compare_reader(inputs, change)


class Binding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = {name: (package.HERE / (name + ".lean")).read_text(encoding="utf-8")
                      for name in ("OctetData", "OctetEvidence")}

    def setUp(self):
        self.members = {}
        goals = []
        for i in range(2):
            raw = package.literal(self.inputs["OctetEvidence"], f"file{i}")
            receipt = json.loads(raw)
            key = package.cert.identity.tagged("evidence", raw)
            self.members["octet.evidence/" + key[7:]] = raw
            goals.append({"id": receipt["id"], "class": "postcondition", "goal": receipt["goal"],
                          "evidence": key, "axioms": [], "status": "proved"})
        self.doc = dict(package={"name": "octet"}, codegen={"target": "x86_64-pc-windows-msvc"},
                        core=package.cert.identity.tagged("core", package.literal(self.inputs["OctetData"], "core")),
                        base=receipt["base"], obligations=goals, assumptions=[])

    def compare(self):
        data = BytesIO()
        with ZipFile(data, "w") as file:
            file.writestr("octet.ofuda", json.dumps(self.doc))
            for name, raw in self.members.items():
                file.writestr(name, raw)
        with ZipFile(data) as archive:
            return package.compare(self.inputs, archive)

    def test_expected(self):
        self.assertEqual(self.compare()["evidence"], [g["evidence"] for g in self.doc["obligations"]])

    def test_missing_claim(self):
        self.doc["obligations"].pop()
        with self.assertRaisesRegex(ValueError, "obligation count"):
            self.compare()

    def test_swapped(self):
        self.doc["obligations"].reverse()
        with self.assertRaisesRegex(ValueError, "boundary claim"):
            self.compare()

    def test_changed_file(self):
        self.members[next(iter(self.members))] += b" "
        with self.assertRaisesRegex(ValueError, "changed boundary certificate"):
            self.compare()

    def test_other_base(self):
        self.doc["base"] = self.doc["core"]
        with self.assertRaisesRegex(ValueError, "boundary claim"):
            self.compare()

    def test_other_core(self):
        self.doc["core"] = self.doc["base"]
        with self.assertRaisesRegex(ValueError, "wrong subject"):
            self.compare()

    def test_unproved(self):
        self.doc["obligations"][0]["status"] = "open"
        with self.assertRaisesRegex(ValueError, "boundary claim"):
            self.compare()


if __name__ == "__main__":
    unittest.main()
