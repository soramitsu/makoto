"""Offline tests for the local copy and report checks. No compiler needed."""
from collections import Counter
from copy import deepcopy
import csv
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import verify


class DriverChecks(unittest.TestCase):
    def setUp(self):
        row = dict(id="main::f#s0.bounds.1", replayed=True, evidence_profile="makoto-linear/4",
                   goal_digest="digest", open_reason=None)
        other = dict(row, id="library::f#s0.bounds.1", evidence_profile="makoto-linear/4-contract-models/1")
        self.data = dict(total=2, replayed=2, open=0, profile="makoto-linear/4",
                         definition_admission_error=None, unadmitted_definitions=[],
                         source_tree="tree", obligations=[row, other])
        self.expected = dict(profile="makoto-linear/4", dependencies=verify.dependency_digest({
            other["id"]: ["digest", True, other["evidence_profile"], None]
        }))

        self.expected.update(total=2, source_tree="tree", expected=verify.goal_digest({
            o["id"]: [o["goal_digest"], o["replayed"], o["evidence_profile"], o["open_reason"]]
            for o in self.data["obligations"]
        }))

    def test_replay_and_reordered_goals(self):
        self.data["obligations"].reverse()
        self.assertEqual(verify.verify_report(self.data, self.expected), 2)

    def test_missing_reference(self):
        for key in ("expected", "total", "source_tree"):
            expected = self.expected.copy()
            del expected[key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify.verify_report(self.data, expected)

    def test_incomplete_driver_report(self):
        self.assertEqual(verify.verify_report(self.data, self.expected), 2)
        with self.assertRaises(ValueError):
            verify.verify_report(dict(self.data, source_tree="other"), self.expected)
        self.data["obligations"][0]["id"] = "main::another#s0.bounds.1"
        with self.assertRaises(ValueError):
            verify.verify_report(self.data, self.expected)

    def test_bad_inventory(self):
        for changes in [dict(total=3), dict(replayed=1), dict(open=1), dict(unadmitted_definitions=["x"]),
                        dict(definition_admission_error="bad"), dict(profile="different")]:
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                verify.verify_report({**self.data, **changes}, self.expected)

    def test_changed_or_missing_goals(self):
        for index, changes in [(0, dict(replayed=False)), (1, dict(goal_digest="new")),
                               (1, dict(evidence_profile="new")), (1, dict(id=self.data["obligations"][0]["id"]))]:
            data = deepcopy(self.data)
            data["obligations"][index].update(changes)
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                verify.verify_report(data, self.expected)
        for item in self.data["obligations"]:
            with self.assertRaises(ValueError):
                verify.verify_report(dict(self.data, total=1, replayed=1, obligations=[item]), self.expected)

    def test_copy_rejects_drift_and_preserves_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            src = root / "src"
            folder = src / "one"
            folder.mkdir(parents=True)
            program = folder / "main.mkt"
            program.write_text("old")
            expected = dict(libraries=dict(one=dict(before=verify.tree_digest(folder))))
            output = root / "out"
            verify.prepare(src, output, expected)
            with self.assertRaises(ValueError):
                verify.prepare(src, output, expected)
            program.write_text("new")
            with self.assertRaises(ValueError):
                verify.prepare(src, root / "second", expected)
            self.assertEqual((output / "one/main.mkt").read_text(), "old")
            self.assertFalse((root / "second").exists())
            self.assertEqual(program.read_text(), "new")

    def test_compiler_protocol(self):
        driver = "ivm/conformance/memory"
        output = json.dumps({"kind": "status"}) + "\n" + json.dumps(dict(self.data, kind="proof-coverage"))
        with patch.object(verify.subprocess, "run") as launch, patch("builtins.print"):
            result = launch.return_value
            result.returncode = 0
            result.stdout = output.encode()
            root = Path("libraries")
            args = (root, driver, "compiler", "wrapper", self.expected)
            self.assertEqual(verify.replay(*args), 2)
            self.assertEqual(launch.call_args.args[0], ["wrapper", "compiler", "--package", root / driver,
                                                        "--message-format", "json", "proof-coverage"])
            self.assertEqual(launch.call_args.kwargs["env"]["KAMOTSU_EVIDENCE_CACHE"], "off")
            for invalid in (b"", result.stdout + b"\n" + result.stdout):
                result.stdout = invalid
                with self.assertRaises(ValueError):
                    verify.replay(*args)
            result.returncode = 1
            result.stdout = output.encode()
            with self.assertRaises(RuntimeError):
                verify.replay(*args)

    def test_recorded_totals(self):
        info = json.loads((verify.HERE / "inventory.json").read_bytes())
        with (verify.HERE / "replay.csv").open() as source:
            rows = list(csv.DictReader(source))
        with (verify.HERE / "original-open.csv").open() as source:
            original = list(csv.DictReader(source))
        self.assertEqual(len(info["libraries"]), 70)
        self.assertEqual(len(rows), len(info["drivers"]))
        self.assertEqual({row["program"] for row in rows}, set(info["drivers"]))
        self.assertEqual(len({(row["program"], row["prior_open_id"]) for row in original}), 105)
        counts = Counter(row["program"] for row in original)
        self.assertEqual(sum(int(row["replayed"]) for row in rows), 467209)
        self.assertEqual(sum(int(row["matched_dependency_goals"] or 0) for row in rows), 424377)
        for row in rows:
            name = row["program"]
            ref = info["drivers"][name]
            self.assertEqual(ref["prior_open"], counts[name])
            self.assertEqual(ref["prior_total"], int(row["prior_goals"]))
            self.assertEqual(ref["total"], int(row["replayed"]))
            self.assertEqual(ref["profile"], row["package_profile"])
            self.assertEqual(ref.get("load_error", ""), row["prior_load_error"])
            self.assertEqual("dependencies" in ref, bool(ref["prior_total"]))
            self.assertEqual(row["open"], "0")
            self.assertRegex(ref["expected"], r"^[0-9a-f]{64}$")
            self.assertRegex(ref["source_tree"], r"^sha256:[0-9a-f]{64}$")

    def test_patches_match_scope(self):
        info = json.loads((verify.HERE / "inventory.json").read_bytes())
        drivers = info["drivers"]
        self.assertEqual(len(drivers), 33)
        self.assertEqual(sum(row["prior_open"] for row in drivers.values()), 105)
        self.assertEqual(sum(row["prior_total"] for row in drivers.values()), 425318)
        self.assertEqual(sorted(row["load_error"] for row in drivers.values() if "load_error" in row),
                         ["E0701", "U0006"])
        seen = set()
        patchdir = verify.HERE / "patches"
        self.assertEqual({p.stem for p in patchdir.glob("*.patch")}, {d.split("/")[0] for d in drivers})
        for path in patchdir.glob("*.patch"):
            self.assertEqual(verify.sha(path), info["libraries"][path.stem]["patch"])
            lines = path.read_text().splitlines()
            old = [line[6:] for line in lines if line.startswith("--- a/")]
            new = [line[6:] for line in lines if line.startswith("+++ b/")]
            self.assertEqual(old, new)
            self.assertTrue(old)
            for relative in old:
                leaf = "Kamotsu.toml" if relative.endswith("/Kamotsu.toml") else "src/main.mkt"
                self.assertTrue(relative.endswith("/" + leaf))
                driver = path.stem + "/" + relative.removesuffix("/" + leaf)
                self.assertIn(driver, drivers)
                if leaf == "Kamotsu.toml":
                    self.assertIn("load_error", drivers[driver])
                seen.add(driver)
        self.assertEqual(seen, set(drivers))


if __name__ == "__main__":
    unittest.main()
