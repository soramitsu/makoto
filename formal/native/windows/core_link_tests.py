"""The bytes printed by makotoc must match both the release and the Lean terms."""

from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import compare_targets
import contract_check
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
            specs = receipt.specifications(name)
            literal = core_link.spec_literal(specs).encode()
            self.assertEqual(original.count(literal), 1)
            altered = core_link.spec_literal({k: v + b"\n" for k, v in specs.items()}).encode()
            for changed in (original.replace(b"0x7d", b"0x7e"), original.replace(b".nat 0", b".nat 1"),
                            original.replace(b".RefinesEntry", b".Agrees"), original.replace(b".refinement", b""),
                            original.replace(b"decode j", b"decode tree"), original.replace(b"by decide +kernel", b"by sorry"),
                            original.replace(literal, altered), original.replace(literal, b"[]"),
                            original.replace(b"sealedFiles releasedCore", b"[] releasedCore", 1),
                            original.replace(b"_contract_checked", b"_unchecked"),
                            original.split(b"_certified :")[0],
                            original.replace(b"Validated releasedCore", b"Validated (0,0)"),
                            original.replace(b"closed_graph" if name == "ledger" else b".validatePrefixes", b"unused"),
                            original.split(b"_validated :")[0]):
                self.assertNotEqual(original, changed)
                path.write_bytes(changed)
                with self.assertRaisesRegex(ValueError, "theorem for " + name):
                    compare_targets.check_core(self.directory, report)
            path.write_bytes(original)
        specs = receipt.specifications("codec")
        self.assertEqual(set(specs), {"src/codec.spec.mkt", "src/wire.spec.mkt"})
        changed = {**specs, "src/wire.spec.mkt": specs["src/wire.spec.mkt"] + b" "}
        read_specs = receipt.specifications
        with patch("receipt.specifications", side_effect=lambda n: changed if n == "codec" else read_specs(n)):
            with self.assertRaisesRegex(ValueError, "theorem for codec"):
                compare_targets.check_core(self.directory, report)
        proof.write_bytes(expected.replace("⟨[], 0⟩", "⟨[], 1⟩", 1).encode())
        with self.assertRaisesRegex(ValueError, "Lean source terms"):
            compare_targets.check_core(self.directory, report)
        (core / "pair.json").write_bytes(self.raw + b"!")
        with self.assertRaisesRegex(ValueError, "digest for pair"):
            compare_targets.check_core(self.directory, report)
        (core / "pair.json").unlink()
        with self.assertRaisesRegex(ValueError, "inventory"):
            compare_targets.check_core(self.directory, report)

    def test_specification_literal_preserves_every_byte_in_path_order(self):
        files = {"src/b.spec.mkt": b"x\r\n\n", "src/a.spec.mkt": "π".encode()}
        self.assertEqual(core_link.spec_literal(files),
                         '[("src/a.spec.mkt", [[207, 128]]), ("src/b.spec.mkt", [[120, 13], [], []])]')
        for changed in (b"x\n\n", b"x\r\n", b"x\r\n\n ", b"x\r\n\n\n"):
            with self.subTest(change=changed):
                self.assertNotEqual(core_link.spec_literal(files),
                                    core_link.spec_literal({**files, "src/b.spec.mkt": changed}))

    def test_json_witness_uses_only_supported_values(self):
        self.assertEqual(core_link.tree({"x": [True, False, 0, None, "-7"]}),
                         '.obj [("x", .arr [.bool true, .bool false, .nat 0, .nil, .str "-7"])]')
        for invalid in (-1, 10**20, 1.0, "\n", "©", "\\", '"', {'"': 0}, ["\\"]):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                core_link.tree(invalid)

    @patch("contract_check.subprocess.run")
    def test_mutations_must_fail_at_the_intended_kernel_equality(self, run):
        message = "error: (kernel) declaration type mismatch, projectCore"
        run.return_value = subprocess.CompletedProcess([], 1, stdout=message, stderr="")
        with patch("builtins.print"):
            contract_check.reject(self.directory, "test", "changed", "projectCore")
        for status, log in ((0, ""), (1, "error: unknown import"), (1, message + " error: timeout"),
                            (1, message.replace("projectCore", "read files")), (2, message)):
            run.return_value = subprocess.CompletedProcess([], status, stdout=log, stderr="")
            with self.subTest(status=status, log=log), self.assertRaisesRegex(ValueError, "failed test control"):
                contract_check.reject(self.directory, "test", "changed", "projectCore")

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
    def test_release_requires_all_four_conclusions_and_exact_axioms(self, compile_module):
        # Only the checker log changes across these repeated replays.
        controls = self.enterContext(patch("contract_check.controls"))
        specs = {name: receipt.specifications(name) for name in self.entries}
        self.enterContext(patch("receipt.specifications", side_effect=specs.__getitem__))
        self.enterContext(patch("write_schedules.source", return_value=""))
        core = self.directory / "core"
        core.mkdir()
        for name in self.entries:
            (core / f"{name}.json").write_bytes(self.raw)
        for writers in (False, True):
            releases = core_link.release_theorems(writers)
            targets = {name.capitalize() + "Release": name for name in releases}
            suffixes = ("_contract_checked", "_release", "_validated", "_certified")
            expected = {name: [name + suffix for suffix in suffixes] for name in releases}
            logs = {name: list(map(refine.axioms, titles)) for name, titles in expected.items()}

            def compile_one(directory, module, code):
                if module not in targets:
                    return []
                name = targets[module]
                printed = [line.removeprefix("#print axioms ") for line in code.splitlines()
                           if line.startswith("#print axioms ")]
                self.assertEqual(printed, expected[name])
                return logs[name]

            def prove():
                return write_schedules.prove_releases(self.directory, self.directory, self.entries, writers=writers)

            compile_module.side_effect = compile_one
            self.assertEqual(prove(), releases)
            controls.assert_called_with(self.directory, self.directory, self.entries, writers=writers)
            for name, valid in list(logs.items()):
                bad = [valid[::-1], valid + [valid[-1]]]
                for i, line in enumerate(valid):
                    bad.append(valid[:i] + valid[i + 1:])
                    for axiom in ("sorryAx", "Lean.ofReduceBool"):
                        bad.append(valid[:i] + [line.replace("Quot.sound", axiom)] + valid[i + 1:])
                for log in bad:
                    with self.subTest(name=name, log=log), patch.dict(logs, {name: log}):
                        with self.assertRaisesRegex(ValueError, "for " + name):
                            prove()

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
