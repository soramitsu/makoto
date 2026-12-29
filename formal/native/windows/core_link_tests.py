"""The bytes printed by makotoc must match both the release and the Lean terms."""

import json
from pathlib import Path
import re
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

    @patch("core_link.source_program", return_value="⟨[], 0⟩")
    @patch("core_link.writer_program", return_value="⟨[], 0⟩")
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

    @patch("refine.reject_contract")
    def test_contract_controls_change_only_the_specification(self, reject):
        root = self.directory / "core"
        root.mkdir()

        def fixture(name, program):
            raw = json.dumps(program, separators=(",", ":")).encode()
            self.entries[name]["core"] = receipt.digest("core", raw)
            (root / f"{name}.json").write_bytes(raw)

        result = {"kind": {"Int": "77"}}
        for _ in range(2):
            result = {"kind": {"Binary": ["eq", None, result]}}
        fixture("octet", {"fns": [None] * 5 + [{"ensures": [None, {"prop": result}]}]})
        fixture("pair", {"fns": [None] * 5 + [{"requires": [1, 2]}]})
        fixture("mask", {"spec_fns": [{"body": {"kind": {"Machine": ["BitXor", 9]}}}]})
        fixture("transfer", {"fns": [None] * 9 + [{"ensures": [1, 2, 3]}]})
        for writers in (False, True):
            refine.contract_controls(self.directory, self.directory, self.entries, writers=writers)
        codes = [call.args[2] for call in reject.call_args_list]
        self.assertEqual(len(codes), 5)
        self.assertIn("read files = spell (interfaces .octet)", codes[0])
        self.assertIn('.str "78"', codes[1])
        self.assertIn('("requires", .arr [])', codes[2])
        self.assertIn('.str "BitOr", .nat 9', codes[3])
        self.assertIn('("ensures", .arr [.nat 1, .nat 2])', codes[4])
        fixture("pair", {"fns": [None] * 5 + [{"requires": []}]})
        with self.assertRaisesRegex(ValueError, "invalid Core proof input"):
            refine.contract_controls(self.directory, self.directory, self.entries, writers=False)
        (root / "mask.json").write_bytes(b"{}")
        with self.assertRaisesRegex(ValueError, "wrong Windows Core digest"):
            refine.contract_controls(self.directory, self.directory, self.entries, writers=True)
        self.assertEqual(reject.call_count, 5)

    @patch("refine.subprocess.run")
    def test_mutations_must_fail_at_the_intended_kernel_equality(self, run):
        message = "error: (kernel) declaration type mismatch, projectCore"
        run.return_value = subprocess.CompletedProcess([], 1, stdout=message, stderr="")
        with patch("builtins.print"):
            refine.reject_contract(self.directory, "test", "changed", "projectCore")
        for status, log in ((0, ""), (1, "error: unknown import"), (1, message + " error: timeout"),
                            (1, message.replace("projectCore", "read files")), (2, message)):
            run.return_value = subprocess.CompletedProcess([], status, stdout=log, stderr="")
            with self.subTest(status=status, log=log), self.assertRaisesRegex(ValueError, "failed test control"):
                refine.reject_contract(self.directory, "test", "changed", "projectCore")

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
        controls = self.enterContext(patch("refine.contract_controls"))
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


class ProjectionTests(unittest.TestCase):
    """Run each fixed program through the same canonical byte boundary as a release."""

    def check_cases(self, fragment, translate, total, successes):
        data = Path(__file__).with_name("projection_cases") / (fragment + "-cases.json")
        cases = json.loads(core_link.run_checker("windows/projection_cases", [], [data.read_bytes()]))
        self.assertEqual(len(cases), total)
        self.assertEqual(sum(term is not None for _, _, term, _ in cases), successes)
        for index, (name, program, term, reason) in enumerate(cases):
            with self.subTest(program=name, case=index):
                raw = program.encode()
                if term is None:
                    with self.assertRaises(ValueError) as error:
                        translate(raw)
                    if reason:
                        self.assertRegex(str(error.exception), reason)
                else:
                    self.assertEqual(translate(raw), term)

    def test_byte_and_buffer_projection(self):
        self.check_cases("reader", core_link.source_program, 88, 10)

    def test_writer_projection(self):
        self.check_cases("writer", core_link.writer_program, 63, 7)


class ReaderTests(unittest.TestCase):
    def test_local_export_requires_explicit_provenance_mode(self):
        args = ["refine.py", "reader", "x86_64", "--inputs", "export", "--makotoc", "makotoc", "--bound", "2"]
        with patch("sys.argv", args), patch("sys.stderr"), self.assertRaises(SystemExit) as error:
            refine.main()
        self.assertEqual(error.exception.code, 2)

    def test_regression_archive_is_regenerated_and_complete(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        check, output = root / "checked", root / "archive"
        check.mkdir()
        image, raw = b"image", b"core"
        origin = {"manifest_sha256": "producer"}
        entry = dict(core=receipt.digest("core", raw),
                     artifact=receipt.digest("artifact", image),
                     toolchain="tool", goals=[["first", "a"], ["second", "b"]], reviewed=False)
        self.enterContext(patch.object(refine, "reader_input", return_value="-- reader inputs"))
        self.enterContext(patch.object(refine, "reader_binding", return_value=(image, entry)))
        # Construct the producer directory independently of archive verification.
        modules = (*refine.MODEL, *core_link.DECODERS, "CoreSource", "DecodeSource",
                   "CoreRefinement", "SourceRefinement", "Reader")
        for module in modules:
            (check / f"{module}.lean").write_bytes(refine.module_path(module).read_bytes())
        (check / "lean-toolchain").write_bytes((refine.ROOT / "formal/lean/lean-toolchain").read_bytes())
        (check / "ReaderInput.lean").write_bytes(b"-- reader inputs")
        (check / "ReaderControls.lean").write_bytes((refine.HERE / "reader_plans/ReaderControls.lean.in").read_bytes())
        parts, proof = refine.reader_proofs([[], [125]], 2)
        for name, code in parts.items():
            (check / f"{name.capitalize()}.lean").write_bytes(code.encode())
        (check / "ReaderProof.lean").write_bytes(proof.encode())
        (check / "Reader.olean").write_bytes(b"never publish this object")
        refine.reader_archive(check, "x86_64", image, raw, entry, origin, output=output)
        files = {f.name: f.read_bytes() for f in output.iterdir()}
        self.assertEqual(len(files), 86)
        self.assertNotIn("Reader.olean", files)

        def verify(producer=origin, tool="tool"):
            return refine.check_reader_archive(output, root, "x86_64", producer, tool)

        self.assertEqual(verify()[:2], (raw, entry["goals"]))
        for name in ("Reader.lean", "ReaderInput.lean", "ReaderControls.lean", "ReaderProof.lean",
                     "Batch64.lean", "core.json", "results.json", "lean-toolchain"):
            with self.subTest(name=name):
                (output / name).write_bytes(files[name] + b"!")
                with self.assertRaises(ValueError):
                    verify()
                (output / name).write_bytes(files[name])
        with self.assertRaisesRegex(ValueError, "toolchains"):
            verify(tool="other")
        with self.assertRaisesRegex(ValueError, "results.json"):
            verify(producer={"unsigned": True})
        (check / "ReaderProof.lean").write_bytes(b"-- unchecked")
        with self.assertRaisesRegex(ValueError, "ReaderProof"):
            refine.reader_archive(check, "x86_64", image, raw, entry, origin, output=root / "bad")
        self.assertFalse((root / "bad").exists())
        (output / "Batch0.lean").rename(output / "Extra.lean")
        with self.assertRaisesRegex(ValueError, "inventory"):
            verify()

    def test_exact_producer_inputs(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for name in ("escape.ofuda", "escape.json", "escape.exe", "provenance.json"):
            (root / name).touch()
        with self.assertRaisesRegex(ValueError, "inventory"):
            refine.reader_binding(root, "x86_64")
        (root / "provenance.json").unlink()
        with self.assertRaisesRegex(ValueError, "inventory"):
            refine.reader_binding(root, "x86_64", signed=True)

    def test_plan_requires_byte_paths_and_connected_prefixes(self):
        for paths in ({}, [False], [[], [True]], [[], ["0"]], [[], [256]], [[], [-1]],
                      [[], [1], [1, 2]], [[], []], [[1]], [[], [1.0]]):
            with self.subTest(paths=paths), self.assertRaises(ValueError):
                refine.reader_proofs(paths, 2)

    def test_batches_split_at_exact_byte_and_cover_both_ends(self):
        # Parse the actual generated terms. The final proof must place each
        # singleton and batch in order, including the last byte of the tape.
        for prefix in ([], [1, 2]):
            for markers in ([], [0, 1, 7, 8, 24, 254, 255], [125], range(256)):
                paths = [prefix[:i] for i in range(len(prefix) + 1)]
                paths.extend(prefix + [i] for i in markers)
                parts, proof = refine.reader_proofs(paths, len(prefix) + 2)
                branch = proof.split(f"Source.Reader.Covers source program bound {prefix} :=\n")[1]
                terms = re.findall(r"batch\d+|single \(i := \d+\) node\d+", branch.splitlines()[0])
                seen, split = [], []
                for term in terms:
                    if term.startswith("batch"):
                        scope = parts[term].split(f"Range source program bound {prefix} ")[1]
                        base, count = map(int, scope.split(" :=")[0].split())
                        self.assertTrue(0 < count <= refine.BLOCK_SIZE)
                    else:
                        base = int(term.split(" := ")[1].split(")")[0])
                        count, child = 1, term.split()[-1]
                        self.assertIn(f"private theorem {child} : Source.Reader.Covers "
                                      f"source program bound {prefix + [base]} :=", proof)
                        split.append(base)
                    seen.extend(range(base, base + count))
                self.assertEqual(seen, list(range(256)))
                self.assertEqual(split, list(markers))

    def test_no_reads_and_adaptive_cover(self):
        parts, proof = refine.reader_proofs([], 0)
        self.assertFalse(parts)
        self.assertIn("leaf (by decide +kernel)", proof)
        parts, proof = refine.reader_proofs([[], [125]], 2)
        self.assertEqual((parts, proof), refine.reader_proofs([[125], []], 2))
        self.assertEqual(len(parts), 65)
        self.assertEqual(proof.count("branch (by decide +kernel)"), 2)
        self.assertIn("single (i := 125) node0", proof)


if __name__ == "__main__":
    unittest.main()
