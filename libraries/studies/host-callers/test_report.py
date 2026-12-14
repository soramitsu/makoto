"""Offline regression tests for the trial source inventory and coverage counts."""
from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

if __package__:
    from . import report
    from .diagnostics.check import check_baseline
else:
    import report
    from diagnostics.check import check_baseline


TREE = "sha256:78f0e85b9704c4c00470873d49bd71446b56cabd463f66a325abb12418fbdc11"


def row(name, replayed, goal="a"):
    return {"id": name, "class": "assert", "goal_digest": goal, "replayed": replayed,
            "open_reason": None if replayed else "no evidence"}


class TrialReport(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for package, module in [("iroha_p2p", "peer"), ("iroha_config", "config")]:
            folder = self.root / package
            (folder / "src").mkdir(parents=True)
            manifest = f'[package]\nname = "{package}"\n[library]\nmodules = ["{module}"]\n'
            if package == "iroha_p2p":
                manifest += '[dependencies]\niroha_config = { path = "../iroha_config" }\n'
            (folder / "Kamotsu.toml").write_text(manifest)
        (self.root / "iroha_p2p/src/peer.mkt").write_text("fn run() {}\n")
        dep = self.root / "iroha_config"
        (dep / "src/config.mkt").write_text("fn read() {}\n")
        (dep / "src/config.spec.mkt").write_text("// spec\n")
        (dep / "src/config.proof.mkt").write_text("// proof\n")
        (dep / "Kotowari.toml").write_text("[policy]\n")
        (dep / "proofs/config").mkdir(parents=True)
        (dep / "proofs/config/read.proof").write_text("proof\n")
        self.data = dict(package="iroha_p2p", source_tree=TREE, profile="makoto-linear/4",
                         definition_admission_error=None, unadmitted_definitions=[],
                         total=2, replayed=1, open=1,
                         obligations=[row("peer::run#s1.assert.1", True),
                                      row("config::read#s1.assert.1", False)])

    def summary(self, complete=False, module=(), **changes):
        (self.root / "coverage.json").write_text(json.dumps(self.data | changes))
        with redirect_stdout(StringIO()) as output:
            report.summarize(SimpleNamespace(export=self.root, previous=None, shared_with=None,
                                             module=module, require_complete=complete))
        return output.getvalue()

    def test_linked_goals_and_strict_mode(self):
        self.assertIn("1/2 including dependencies, 1/1 in the root modules", self.summary())
        with self.assertRaisesRegex(ValueError, "1 open"):
            self.summary(complete=True)
        with self.assertRaisesRegex(ValueError, "Expected coverage for iroha_p2p"):
            self.summary(package="iroha_config")
        for changes in [{"total": 1}, {"replayed": True}, {"unadmitted_definitions": ["config::read"]},
                        {"obligations": [self.data["obligations"][0]] * 2}]:
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.summary(**changes)

    def test_module_details_keep_the_full_gate(self):
        output = self.summary(module=["peer", "config"])
        self.assertIn("peer replayed 1/1, open by class none", output)
        self.assertIn("config replayed 0/1, open by class 1 assert", output)
        with self.assertRaisesRegex(ValueError, "1 open"):
            self.summary(complete=True, module=["peer"])
        with self.assertRaisesRegex(ValueError, "No obligations"):
            self.summary(module=["conf"])

    def test_current_tree_covers_both_libraries(self):
        self.assertEqual(report.inventory(self.root), ("iroha_p2p", {"peer"}, TREE))
        for file in self.root.glob("*/**/*"):
            if file.is_file():
                with self.subTest(file=file):
                    original = file.read_bytes()
                    file.write_bytes(original + b"\n")
                    with self.assertRaisesRegex(ValueError, "Source tree mismatch"):
                        self.summary()
                    file.write_bytes(original)

    def test_changed_goals_retirements_and_regressions(self):
        old = {k: row(k, False) for k in ["closed", "changed", "retired"]}
        new = {"closed": row("closed", True), "changed": row("changed", True, "b"),
               "new": row("new", False)}
        with redirect_stdout(StringIO()) as output:
            report.compare(old, new)
            self.assertIn("1 unchanged goals closed, 1 previously open IDs replayed", output.getvalue())
            self.assertIn("1 retired while open, 1 new open IDs, 0 reopened", output.getvalue())
            with self.assertRaisesRegex(ValueError, "reopened"):
                report.compare(new, old)

    def test_shared_requires_the_same_class_and_all_outcomes_open(self):
        keys = ["mod::same", "mod::changed", "mod::different_class", "mod::proved"]
        reports = {name: {k: row(k, False) for k in keys} for name in ("client", "config", "peer")}
        reports["peer"]["mod::changed"] = row("mod::changed", False, "b")
        reports["config"]["mod::different_class"]["class"] = "bounds"
        reports["client"]["mod::proved"] = row("mod::proved", True)
        with redirect_stdout(StringIO()) as output:
            report.shared(reports)
        self.assertIn("2 common open IDs with matching classes, 1 with identical goal", output.getvalue())
        self.assertIn("mod (2)", output.getvalue())

    def test_configuration_rejects_traded_gaps_and_changed_inventories(self):
        rows = {r["id"]: r for r in self.data["obligations"]}
        first, second = rows
        baseline = {
            "ordered_ids_and_classes": hashlib.sha256(
                f"{first}\tassert\n{second}\tassert\n".encode()).hexdigest(),
            "open_assertions": [second], "unpaired": ["config::read"], "tests": 1, "examples": 2,
        }
        cases = "all cases\t1 tests\t2 examples\t42 steps\t3 checks held"
        lines = ["inventory", "O0913\tmissing\tconfig::read", cases]
        check_baseline(rows, lines, baseline)
        check_baseline(rows | {second: row(second, True)}, ["inventory", cases], baseline)
        traded = {first: row(first, False), second: row(second, True)}
        with self.assertRaisesRegex(ValueError, "New open"):
            check_baseline(traded, lines, baseline)
        with self.assertRaisesRegex(ValueError, "specification"):
            check_baseline(rows, ["inventory", "O0914\tmissing\tpeer::run", cases], baseline)
        with self.assertRaisesRegex(ValueError, "case counts"):
            check_baseline(rows, lines[:-1], baseline)
        for altered in (dict(reversed(list(rows.items()))), {first: rows[first]},
                        rows | {first: rows[first] | {"class": "bounds"}}):
            with self.assertRaisesRegex(ValueError, "IDs and classes"):
                check_baseline(altered, lines, baseline)


if __name__ == "__main__":
    unittest.main()
