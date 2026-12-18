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
        refine.write_module(proof.parent, "CorePrograms", expected)
        writes = self.directory / "writes"
        writes.mkdir()
        terms = core_link.programs(self.directory, self.entries, writers=True)
        self.assertEqual(writer.call_count, 7)
        refine.write_module(writes, "WriterPrograms", terms)
        for name in core_link.WRITERS:
            refine.write_module(writes, name.capitalize() + "Source", write_schedules.core_theorem(name))
        for name in self.entries:
            root = writes if name in core_link.WRITERS else proof.parent
            path = root / f"{name.capitalize()}Release.lean"
            path.write_bytes(core_link.release_proof(name, self.raw).encode())
        report = dict(entries=self.entries)
        peer = compare_targets.check_core(self.directory, report)
        self.assertEqual(peer, {name: self.raw for name in core_link.FIXTURES})
        self.assertEqual(compare_targets.check_core(self.directory, report, peer), peer)
        for name in core_link.FIXTURES:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, name + " Core bytes"):
                compare_targets.check_core(self.directory, report, {**peer, name: self.raw + b" "})
        self.assertEqual(set(core_link.FIXTURES), set(refine.FIXTURES))
        self.assertEqual(set(core_link.WRITERS), set(write_schedules.CHUNKS))
        path = writes / "LedgerSource.lean"
        path.write_bytes(write_schedules.core_theorem("fill").encode())
        with self.assertRaisesRegex(ValueError, "theorem for ledger"):
            compare_targets.check_core(self.directory, report)
        path.write_bytes(write_schedules.core_theorem("ledger").encode())
        for name in ("ledger", "pair"):
            root = writes if name in core_link.WRITERS else proof.parent
            path = root / f"{name.capitalize()}Release.lean"
            original = path.read_bytes()
            for changed in (original.replace(b"0x7d", b"0x7e"), original.replace(b".nat 0", b".nat 1"),
                            original.replace(b".RefinesEntry", b".Agrees"), original.replace(b".refinement", b""),
                            original.replace(b"decode j", b"decode tree"), original.replace(b"by decide +kernel", b"by sorry"),
                            original.replace(b"Validated releasedCore", b"Validated (0,0)"),
                            original.replace(b"closed_graph" if name == "ledger" else b".validatePrefixes", b"unused"),
                            original.split(b"_validated :")[0]):
                self.assertNotEqual(original, changed)
                path.write_bytes(changed)
                with self.assertRaisesRegex(ValueError, "theorem for " + name):
                    compare_targets.check_core(self.directory, report)
            path.write_bytes(original)
        proof.write_bytes(expected.replace("⟨[], 0⟩", "⟨[], 1⟩", 1).encode())
        with self.assertRaisesRegex(ValueError, "Lean source terms"):
            compare_targets.check_core(self.directory, report)
        (core / "pair.json").write_bytes(self.raw + b"!")
        with self.assertRaisesRegex(ValueError, "digest for pair"):
            compare_targets.check_core(self.directory, report)
        (core / "pair.json").unlink()
        with self.assertRaisesRegex(ValueError, "inventory"):
            compare_targets.check_core(self.directory, report)

    def test_json_witness_uses_only_supported_values(self):
        self.assertEqual(core_link.tree({"x": [True, False, 0, None, "-7"]}),
                         '.obj [("x", .arr [.bool true, .bool false, .nat 0, .nil, .str "-7"])]')
        for invalid in (-1, 10**20, 1.0, "\n", "©", "\\", '"', {'"': 0}, ["\\"]):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                core_link.tree(invalid)

    @patch("refine.compile_module", return_value=[])
    def test_release_proof_requires_the_kernel_conclusion(self, compile_module):
        core = self.directory / "core"
        core.mkdir()
        for name in self.entries:
            (core / f"{name}.json").write_bytes(self.raw)
        for writers in (False, True):
            with self.assertRaisesRegex(ValueError, "release proof dependencies"):
                write_schedules.prove_releases(self.directory, self.directory, self.entries, writers=writers)

    @patch("refine.compile_module")
    def test_release_proof_also_requires_full_validation(self, compile_module):
        core = self.directory / "core"
        core.mkdir()
        for name in self.entries:
            (core / f"{name}.json").write_bytes(self.raw)
        for writers in (False, True):
            releases = core_link.release_theorems(writers)
            for omitted in releases:
                def compile_one(directory, module, code):
                    for name, title in releases.items():
                        if module == name.capitalize() + "Release":
                            self.assertIn(f"#print axioms {name}_validated", code)
                            if name == omitted:
                                return [refine.axioms(title)]
                            return [refine.axioms(title), refine.axioms(name + "_validated")]
                    return []
                compile_module.side_effect = compile_one
                with self.subTest(omitted=omitted), self.assertRaisesRegex(ValueError, "for " + omitted):
                    write_schedules.prove_releases(self.directory, self.directory, self.entries, writers=writers)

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
