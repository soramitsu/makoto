"""The bytes printed by makotoc must match both the release and the Lean terms."""

from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import compare_targets
import core_link
import diagnostic_schedules
import receipt
import refine
import write_schedules


class CoreLinkTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        self.raw = b'{"entry":0,"fns":[]}'
        self.entries = {name: {"core": receipt.digest("core", self.raw)} for name in core_link.FIXTURES}

    @patch("core_link.subprocess.run")
    def test_checked_export_disables_cache_and_rechecks_identity(self, run):
        run.return_value = subprocess.CompletedProcess([], 0, stdout=self.raw + b"\n")
        core_link.export(Path("makotoc"), self.directory, self.entries)
        for name, invocation in zip(core_link.FIXTURES, run.call_args_list, strict=True):
            self.assertEqual(invocation.args[0][1], "emit-core")
            self.assertEqual(invocation.args[0][2].name, name)
            self.assertTrue(invocation.kwargs["check"])
            self.assertEqual(invocation.kwargs["env"]["KAMOTSU_EVIDENCE_CACHE"], "off")
            self.assertEqual(invocation.kwargs["env"]["PATH"], "")
            self.assertEqual((self.directory / "core" / f"{name}.json").read_bytes(), self.raw)
        other = self.directory / "other"
        other.mkdir()
        run.return_value.stdout = b"{}\n"
        with self.assertRaisesRegex(ValueError, "differs"):
            core_link.export(Path("makotoc"), other, self.entries)

    @patch("core_link.core_translate.translate", return_value="⟨[], 0⟩")
    @patch("core_link.writer_translate.translate", return_value="⟨[], 0⟩")
    def test_archive_reconstructs_terms_from_all_releases(self, writer, translate):
        core = self.directory / "core"
        core.mkdir()
        for name in self.entries:
            (core / f"{name}.json").write_bytes(self.raw)
        proof = self.directory / "diagnostics/CorePrograms.lean"
        proof.parent.mkdir()
        expected = core_link.programs(self.directory, self.entries)
        self.assertEqual(translate.call_count, 3)
        proof.write_text(expected, encoding="utf-8")
        writes = self.directory / "writes"
        writes.mkdir()
        terms = core_link.programs(self.directory, self.entries, writers=True)
        self.assertEqual(writer.call_count, 7)
        (writes / "WriterPrograms.lean").write_text(terms, encoding="utf-8")
        for name in core_link.WRITERS:
            path = writes / f"{name.capitalize()}Source.lean"
            path.write_text(write_schedules.core_theorem(name), encoding="utf-8")
        report = dict(entries=self.entries)
        compare_targets.check_core(self.directory, report)
        self.assertEqual(set(core_link.FIXTURES), set(refine.FIXTURES))
        self.assertEqual(set(core_link.WRITERS), set(write_schedules.CHUNKS))
        path = writes / "LedgerSource.lean"
        path.write_text(write_schedules.core_theorem("fill"), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "theorem for ledger"):
            compare_targets.check_core(self.directory, report)
        path.write_text(write_schedules.core_theorem("ledger"), encoding="utf-8")
        proof.write_text(expected.replace("⟨[], 0⟩", "⟨[], 1⟩", 1), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Lean source terms"):
            compare_targets.check_core(self.directory, report)
        (core / "pair.json").write_bytes(self.raw + b"!")
        with self.assertRaisesRegex(ValueError, "digest for pair"):
            compare_targets.check_core(self.directory, report)
        (core / "pair.json").unlink()
        with self.assertRaisesRegex(ValueError, "inventory"):
            compare_targets.check_core(self.directory, report)

    @patch("refine.compile_module")
    def test_missing_or_unchecked_conclusion_leaves_result_open(self, compile_module):
        for name in core_link.FIXTURES:
            writers = name in core_link.WRITERS
            driver = write_schedules if writers else diagnostic_schedules
            for bad in ([], [refine.axioms("wrong")], [f"'{name}_core' depends on axioms: [sorryAx]"]):
                def compile_one(directory, module, code):
                    if module == name.capitalize() + "Source":
                        return bad
                    for item, title in core_link.theorems(writers).items():
                        if module == item.capitalize() + "Source":
                            return [refine.axioms(title)]
                    return []
                compile_module.side_effect = compile_one
                with self.subTest(name=name, result=bad), self.assertRaisesRegex(ValueError, name):
                    driver.prove_core(self.directory, "")


if __name__ == "__main__":
    unittest.main()
