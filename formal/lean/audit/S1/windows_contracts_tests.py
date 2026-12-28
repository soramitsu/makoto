"""Regressions for receipt ownership and Windows input staging."""

import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
from zipfile import ZipFile

import windows_contracts as audit


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.tree = Path(work.name)
        self.args = SimpleNamespace(reviewed=self.tree)
        self.program = {
            "spec_fns": [], "lemmas": [],
            "fns": [self.item("unused"), self.item("run")],
            "examples": [self.item("case")],
        }

    @staticmethod
    def item(name):
        return {"name": {"module": "main", "name": name}}

    def package(self, changes=None, owner="run", corrupt=False):
        self.files = []
        self.packet = {"base": "base", "obligations": []}
        with ZipFile(self.tree / "transfer.zip", "w") as archive:
            for i, name in enumerate((owner, "case", "run")):
                goal = {
                    "id": f"main::{name}#{i}", "goal": f"goal-{i}", "status": "proved",
                    "class": "example" if i == 1 else "postcondition", "axioms": [],
                }
                proof = {"base": "base", "goal": goal["goal"], "id": goal["id"]}
                if i == 0 and changes:
                    proof.update(changes)
                raw = json.dumps(proof).encode()
                self.files.append(raw)
                goal["evidence"] = audit.cert.identity.tagged("evidence", raw)
                self.packet["obligations"].append(goal)
                key = audit.cert.identity.file_key(goal["evidence"])
                archive.writestr(f"transfer.evidence/{key}", raw + (b" " if corrupt else b""))

    def rows(self):
        return audit.scalar_rows("transfer", self.args, json.dumps(self.program).encode(), self.packet)

    def test_order_and_empty_slots(self):
        self.package()
        rows = self.rows()
        self.assertEqual(rows, [[], [self.files[0], self.files[2]]])
        folder = self.tree / "input"
        audit.stage(folder, b"core", rows)
        self.assertEqual((folder / "counts").read_text().splitlines(), ["0", "2"])
        self.assertEqual((folder / "1.1.cert").read_bytes(), self.files[2])
        self.assertFalse((folder / "0.0.cert").exists())

    def test_identified_receipt_from_another_claim(self):
        for field in ("base", "id", "goal"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "inconsistent receipt"):
                self.package({field: "different"})
                self.rows()

    def test_receipt_bytes(self):
        self.package(corrupt=True)
        with self.assertRaisesRegex(ValueError, "inconsistent receipt"):
            self.rows()

    def test_unknown_owner_and_ambiguous_name(self):
        self.package(owner="unknown")
        with self.assertRaisesRegex(ValueError, "unclassified goal"):
            self.rows()
        self.program["examples"].append(self.item("run"))
        with self.assertRaisesRegex(ValueError, "ambiguous name"):
            self.rows()

    def test_repeated_open_or_assumed(self):
        for edit in ({"status": "open"}, {"axioms": ["extra"]}, {"id": "main::run#0"}):
            self.package()
            self.packet["obligations"][-1].update(edit)
            with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, "repeated or open goal"):
                self.rows()

    def test_definition_route_has_no_scalar_rows(self):
        self.package()
        self.program["lemmas"] = [self.item("law")]
        self.assertIsNone(self.rows())
        folder = self.tree / "defined"
        audit.stage(folder, b"core", self.rows())
        self.assertFalse((folder / "counts").exists())

    def test_mixed_compiler_or_target(self):
        with ZipFile(self.tree / "octet.zip", "w"):
            pass
        with (
            patch.object(audit.data_package, "compare"),
            patch.object(audit.data_package, "sources"),
            patch.dict(audit.real.SUITES, {"windows-release": ["octet", "transfer"]}),
        ):
            for i, identity in enumerate((("arm", "build"), ("x64", "other"))):
                root = self.tree / str(i)
                root.mkdir()
                records = [([b"core"], tag, []) for tag in (("x64", "build"), identity)]
                with patch.object(audit, "released", side_effect=records), self.assertRaisesRegex(
                    ValueError, "mixed target or compiler build"
                ):
                    audit.inputs(root, self.args)


if __name__ == "__main__":
    unittest.main()
