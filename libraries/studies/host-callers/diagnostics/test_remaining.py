"""Offline tests for the remaining-work report and source links."""

import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import remaining
else:
    import remaining
from report import inventory


class Remaining(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.export = self.root / "trial #1"
        self.table = self.root / "open.tsv"
        self.output = self.root / "checks/report.md"
        for name in ("iroha", "codec"):
            folder = self.export / name
            (folder / "src").mkdir(parents=True)
            dep = '[dependencies]\ncodec = {path="../codec"}\n' if name == "iroha" else ""
            (folder / "Kamotsu.toml").write_text(
                f'[package]\nname="{name}"\n[library]\nmodules=["{name}"]\n{dep}'
                '[toolchain]\nmakoto = "0.2.0"\nproof_profile = "makoto-linear/4"\n')
            (folder / f"src/{name}.mkt").write_text("fn f() {\n}\n")
        self.rows = [
            ["iroha", "root", "function", "src/codec.mkt:2:1", "precondition",
             "iroha::f#s1.precondition.1", "first", "no evidence"],
            ["iroha", "dependency", "test", "src/codec.mkt:1:1", "assert",
             "codec::f#s1.assert.1", "second", "no evidence"],
            ["iroha", "dependency", "spec", "generated", "spec_wf",
             "codec::g#d.spec_wf.1", "third", "no evidence"],
        ]
        self.coverage = dict(package="iroha", source_tree=inventory(self.export)[2],
                             profile="makoto-linear/4", definition_admission_error=None,
                             unadmitted_definitions=[], replayed=0, total=3, open=3,
                             open_reasons={"no evidence": 3}, translation_counts={},
                             obligations=[dict(zip(remaining.COLUMNS[4:], r[4:]), replayed=False,
                                               translation=None, evidence_profile=None)
                                          for r in self.rows])
        self.coverage_path = self.export / "coverage.json"
        self.coverage_path.write_text(json.dumps(self.coverage))

    def render(self, rows):
        with self.table.open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t")
            writer.writerow(remaining.COLUMNS)
            writer.writerows(rows)
        trials = remaining.read_goals([self.export], self.table)
        return "\n".join(remaining.markdown(trials, self.output))

    def test_reasons_are_counted_per_program_and_stay_inside_the_table(self):
        common = {"id": "codec::f#s1.assert.1", "open_reason": "branch limit"}
        trials = {
            "iroha": [common, {"open_reason": "a | b\n<unknown>"}],
            "iroha_p2p": [common, {"open_reason": "branch limit"}],
            "iroha_config": [],
        }
        self.assertEqual(list(remaining.reason_table(trials))[1:], [
            "| Recorded reason | iroha | iroha_p2p | iroha_config |",
            "| --- | ---: | ---: | ---: |",
            "| branch limit | 1 | 2 | 0 |",
            "| a &#124; b &lt;unknown&gt; | 1 | 0 | 0 |",
        ])
        self.assertEqual(list(remaining.reason_table({"iroha": []})), [])

    def test_overlap_counts_ids_once_and_distinguishes_changed_goals_and_reasons(self):
        def goal(key, digest="same", reason="limit", kind="assert"):
            return {"id": key, "class": kind, "goal_digest": digest, "open_reason": reason}

        trials = {
            "iroha_config": [goal("all")],
            "iroha": [goal("pair"), goal("all"), goal("client"), goal("same")],
            "iroha_p2p": [goal("all", "new"), goal("same"), goal("pair", kind="bounds", reason="other")],
        }
        lines = list(remaining.overlap_table(trials))
        self.assertIn("8 open entries contain **4 distinct IDs**", lines[1])
        self.assertEqual(lines[4:], [
            "| iroha_config, iroha, iroha_p2p | 1 | 1 | 0 |",
            "| iroha, iroha_p2p | 2 | 1 | 1 |",
            "| iroha | 1 | 0 | 0 |",
        ])
        self.assertEqual(list(remaining.overlap_table({"iroha": trials["iroha"]})), [])
        self.assertEqual(list(remaining.overlap_table({"iroha": [], "iroha_p2p": []})), [])

    def test_distinct_classes_keep_shared_ids_and_count_affected_tests_once(self):
        rows = [
            {"id": "m::a#s1.assert.1", "class": "assert", "kind": "test"},
            {"id": "m::a#s2.overflow.1", "class": "overflow", "kind": "test"},
            {"id": "m::b#s1.assert.1", "class": "assert", "kind": "test"},
        ]
        lines = remaining.markdown({"iroha": rows}, self.output)
        self.assertIn("| iroha | 3 | 3 | 2 | 0 | 0 |", lines)
        trials = {"iroha": rows, "iroha_p2p": [rows[0], rows[1] | {"class": "bounds"}]}
        self.assertEqual(list(remaining.class_table(trials))[3:], [
            "| assert | 2 |", "| bounds, overflow | 1 |",
        ])
        self.assertEqual(list(remaining.class_table({"iroha": []})), [])

    def test_generated_and_cross_module_locations(self):
        result = self.render(self.rows)
        self.assertIn("| iroha | 3 | 1 | 1 | 2 | 1 |", result)
        self.assertIn("(../trial%20%231/codec/src/codec.mkt#L2)", result)
        self.assertIn("| generated | 1 | 1 | 1 spec_wf | codec::g |", result)
        self.assertIn("#L1) | 1 | 1 | 1 assert | codec::f |", result)

    def test_profiled_test_report_requires_matching_root_and_reports_its_profile(self):
        self.render(self.rows)
        profile = "makoto-linear/5"
        with self.assertRaisesRegex(ValueError, "Expected makoto-linear/5"):
            remaining.read_goals([self.export], self.table, profile=profile)
        manifest = self.export / "iroha/Kamotsu.toml"
        manifest.write_text(manifest.read_text().replace("makoto-linear/4", profile))
        self.coverage.update(source_tree=inventory(self.export)[2], profile=profile)
        self.coverage_path.write_text(json.dumps(self.coverage))
        trials = remaining.read_goals([self.export], self.table, profile=profile)
        text = "\n".join(remaining.markdown(trials, self.output, profile=profile))
        self.assertIn("Proof profile `makoto-linear/5`", text)

    def test_only_the_ordered_complete_inventory_is_accepted(self):
        for rows in (self.rows[::-1], self.rows[:-1], self.rows + self.rows):
            with self.assertRaises(ValueError):
                self.render(rows)
        for column in range(len(remaining.COLUMNS)):
            changed = self.rows[0].copy()
            changed[column] = "changed"
            with self.subTest(column=column), self.assertRaises(ValueError):
                self.render([changed, *self.rows[1:]])

    def test_locations_use_exact_exported_paths_and_valid_coordinates(self):
        for location in ("../codec/src/codec.mkt:1:1", "src/../src/codec.mkt:1:1",
                         "src/*.mkt:1:1", "/src/codec.mkt:1:1", "src/missing.mkt:1:1",
                         "src/codec.mkt:0:1", "src/codec.mkt:3:1", "src/codec.mkt:2:3"):
            self.rows[0][3] = location
            with self.subTest(location=location), self.assertRaises(ValueError):
                self.render(self.rows)

    def test_stale_source_and_indirect_source_are_rejected(self):
        source = self.export / "codec/src/codec.mkt"
        source.write_text("changed")
        with self.assertRaisesRegex(ValueError, "Source tree mismatch"):
            self.render(self.rows)
        target = self.root / "other.mkt"
        target.write_text("fn f() {\n}\n")
        source.unlink()
        source.symlink_to(target)
        with self.assertRaisesRegex(ValueError, "indirect source"):
            self.render(self.rows)

    def test_fully_replayed_export_remains_visible(self):
        self.coverage.update(replayed=3, open=0, open_reasons={}, translation_counts={"direct": 3})
        for goal in self.coverage["obligations"]:
            goal.update(replayed=True, open_reason=None, translation="direct", evidence_profile="makoto-linear/4")
        self.coverage_path.write_text(json.dumps(self.coverage))
        self.assertIn("| iroha | 0 | 0 | 0 | 0 | 0 |", self.render([]))


if __name__ == "__main__":
    unittest.main()
