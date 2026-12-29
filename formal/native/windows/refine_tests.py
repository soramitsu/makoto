"""Regression checks for Windows proof generation and the runtime boundary."""

import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from subprocess import CompletedProcess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import diagnostic_schedules
import receipt
import refine
import write_schedules


def observation(output, status, error=b"", live=()):
    return f"⟨{list(output)}, {status}, {list(error)}, {list(live)}⟩"


class RefinementTests(unittest.TestCase):
    def test_terminal_proofs_require_unambiguous_response_indices(self):
        frames = ["root", "failure", "stall", "full"]
        links = [[1, 2, 3], [], [], []]
        for arch in ("aarch64", "x86_64"):
            code = diagnostic_schedules.terminal_source(arch, frames, links)
            self.assertEqual(code.count("theorem terminal"), 3)
            for bad in ([[1, 2, 2], [], [], []], [[1, 2, 0], [], [], []], links[:-1], []):
                with self.subTest(arch=arch, links=bad), self.assertRaises(ValueError):
                    diagnostic_schedules.terminal_source(arch, frames, bad)

    @patch("refine.compile_module")
    def test_pair_error_proofs_require_the_actual_conclusion(self, compile_module):
        for case in diagnostic_schedules.FAILURES:
            module = "".join(part.capitalize() for part in case.split("_"))
            for result in ([], [refine.axioms("stable_graph")], ["'pair_normal' depends on axioms: [sorryAx]"]):
                compile_module.return_value = result
                with self.assertRaisesRegex(ValueError, case):
                    diagnostic_schedules.conclude(Path("."), case, module, 494)

    def test_writer_indices_are_bounded_and_counted(self):
        graph = ["2 3", "1 1 1\tfirst", "\tlast"]
        self.assertEqual(write_schedules.parse_graph(graph), (["first", "last"], [[1, 1, 1], []]))
        for bad in ([], graph[:-1], ["2 4", *graph[1:]], ["1 1", "1\tfirst"],
                    ["1 1", "-1\tfirst"], ["1 1", "0\t"], ["1 1", "0 first"]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                write_schedules.parse_graph(bad)

    def model_hashes(self):
        files = [refine.HERE / f"{name}.lean" for name in refine.MODEL]
        return {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in files}

    def test_sweeps_require_the_same_machine_model(self):
        hashes = self.model_hashes()
        refine.check_model(dict(source_sha256=hashes))
        for name in hashes:
            with patch.dict(hashes, {name: "changed"}), self.assertRaisesRegex(ValueError, name):
                refine.check_model(dict(source_sha256=hashes))
        with self.assertRaisesRegex(ValueError, "Windows.lean"):
            refine.check_model({})

    @patch("refine.compile_module")
    def test_writer_proofs_require_both_theorems(self, compile_module):
        entries = {name: dict(chunks=[[65]]) for name in write_schedules.CHUNKS}
        for log in ([], [refine.axioms("mask_writes")],
                    [refine.axioms("mask_writes"), "'mask_successful_writes' depends on axioms: [sorryAx]"]):
            compile_module.side_effect = lambda d, m, code: log if m == "MaskWrites" else []
            with self.assertRaisesRegex(ValueError, "mask"):
                write_schedules.prove_outputs(Path("."), entries)

    def test_writer_chunks(self):
        self.assertEqual(set(write_schedules.CHUNKS), set(refine.FIXTURES) - {"pair", "octet", "workspace"})
        for name, lengths in write_schedules.CHUNKS.items():
            with self.subTest(name=name):
                data = bytes(range(sum(lengths)))
                chunks = write_schedules.split_output(name, data)
                self.assertTrue(all(chunks))
                self.assertEqual([len(c) for c in chunks], lengths)
                self.assertEqual(b"".join(map(bytes, chunks)), data)
                for changed in (data[:-1], data + b"!"):
                    with self.assertRaisesRegex(ValueError, "length"):
                        write_schedules.split_output(name, changed)

    @patch.dict(write_schedules.CHUNKS, {"mask": [6, 6]}, clear=True)
    @patch("write_schedules.receipt.parse_image")
    def test_writer_report_binding(self, parse):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            exe = directory / "mask.exe"
            binary = b"test executable"
            exe.write_bytes(binary)
            entry = dict(artifact=receipt.digest("artifact", binary), exit_status=0,
                         stdout_hex=b"first\nagain\n".hex())
            report = dict(architecture="aarch64", entries=dict(mask=entry), source_sha256=self.model_hashes())
            bound = write_schedules.load_inputs(directory, "aarch64", report)
            self.assertEqual(bound["mask"], (binary, [list(b"first\n"), list(b"again\n")]))
            parse.assert_called_once_with(binary, "aarch64")
            with self.assertRaisesRegex(ValueError, "architecture"):
                write_schedules.load_inputs(directory, "x86_64", report)
            for field, value in (("exit_status", 1), ("artifact", "other"), ("stdout_hex", "00")):
                with patch.dict(entry, {field: value}), self.assertRaises(ValueError):
                    write_schedules.load_inputs(directory, "aarch64", report)
            exe.write_bytes(binary + b"!")
            with self.assertRaisesRegex(ValueError, "release report"):
                write_schedules.load_inputs(directory, "aarch64", report)

    def test_diagnostic_report_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            args = SimpleNamespace(arch="aarch64", inputs=directory, report=directory / "results.json")
            entries = {}
            for name in ("octet", "workspace", "pair"):
                binary = name.encode()
                (directory / f"{name}.exe").write_bytes(binary)
                entries[name] = dict(artifact=receipt.digest("artifact", binary))
            report = dict(architecture=args.arch, entries=entries, source_sha256=self.model_hashes())
            for field, changed in (("architecture", "x86_64"), ("source_sha256", {})):
                with patch.dict(report, {field: changed}), self.assertRaises(ValueError):
                    args.report.write_text(json.dumps(report))
                    diagnostic_schedules.run(args, directory)
            with patch("receipt.parse_image"):
                for name in entries:
                    with patch.dict(entries[name], artifact="changed"), self.assertRaisesRegex(ValueError, name):
                        args.report.write_text(json.dumps(report))
                        diagnostic_schedules.run(args, directory)

    @patch("refine.compile_module")
    def test_diagnostic_controls_require_complete_proofs(self, compile_module):
        entries = {"workspace_alloc": {"frames": 593}}
        for result in ([], [refine.axioms("wrong")], ["'workspace_all' depends on axioms: [sorryAx]"]):
            compile_module.side_effect = lambda d, m, code: result if m == "WorkspaceAll" else []
            with self.assertRaisesRegex(ValueError, "workspace"):
                diagnostic_schedules.prove_controls(Path("."), "aarch64", {}, entries)

    @patch("diagnostic_schedules.receipt.parse_image")
    @patch("refine.parsed_image", return_value="")
    @patch("refine.compile_module")
    def test_arbitrary_read_errors_require_the_expected_proof(self, compile_module, parsed, parse):
        for case in ("octet_read", "pair_first_read"):
            title = case + "_fatal"
            compile_module.side_effect = [[], [refine.axioms(title)]]
            self.assertEqual(diagnostic_schedules.prove_errors(Path("."), "x86_64", b"", case, 494), title)
            for bad in ([], [refine.axioms("wrong")], [f"'{title}' depends on axioms: [sorryAx]"]):
                compile_module.side_effect = [[], bad]
                with self.assertRaisesRegex(ValueError, case):
                    diagnostic_schedules.prove_errors(Path("."), "x86_64", b"", case, 494)

    @patch("refine.compile_module")
    def test_all_pair_cases_share_one_checked_program(self, compile_module):
        controls = {"pair": "pair_normal", "pair_first_read": "pair_first_read_fatal",
                    "pair_second_read": "pair_second_read_fatal",
                    "pair_first_alloc": "pair_first_alloc_failure",
                    "pair_second_alloc": "pair_second_alloc_failure"}
        for bad in ([], [refine.axioms("pair_controls")], ["'pair_all' depends on axioms: [sorryAx]"]):
            compile_module.side_effect = [[], bad]
            with self.assertRaisesRegex(ValueError, "combined pair"):
                diagnostic_schedules.verify_cases(Path("."), controls)
            self.assertNotIn("pair_all", controls)
        compile_module.side_effect = [[], [refine.axioms("pair_all")]]
        diagnostic_schedules.verify_cases(Path("."), controls)
        _, module, code = compile_module.call_args.args
        self.assertEqual(module, "PairAll")
        self.assertEqual(controls["pair_all"], "pair_all")
        self.assertIn("pair_controls (file := program)", code)
        for case in diagnostic_schedules.FAILURES:
            namespace = diagnostic_schedules.scope(case)
            self.assertIn(f"import {namespace}All\n", code)
            self.assertIn(f"@{namespace}.{controls[case]}\n", code)

    @patch("refine.compile_module")
    def test_read_proofs_require_checked_theorems(self, compile_module):
        expected = {"PairExecution": "pair_stream_entry", "PairReads": "pair_read_entry",
                    "OctetReads": "octet_read_entry"}
        for target, title in expected.items():
            for log in ([], [refine.axioms("pair_suffix")],
                        [f"'{title}' depends on axioms: [sorryAx]"]):
                with self.subTest(target=target, log=log):
                    def replay(directory, module, source):
                        if module == target:
                            return log
                        return [refine.axioms(expected[module])] if module in expected else []
                    compile_module.side_effect = replay
                    with self.assertRaisesRegex(ValueError, target):
                        refine.read_inputs(Path("."), 2)

    def test_pair_sweep_has_no_gaps(self):
        for jobs in (1, 2, 3, 6, 11):
            cursor = 0
            for start, stop in refine.pair_ranges(jobs):
                self.assertEqual(start, cursor)
                self.assertGreater(stop, start)
                cursor = stop
            self.assertEqual(cursor, 65793)

    def test_pair_status_transcripts(self):
        statuses = bytes(refine.PAIR_COUNT)
        refine.compare_statuses(statuses, statuses)
        for bad in (statuses[:-1], statuses + b"!"):
            with self.assertRaisesRegex(ValueError, "incomplete"):
                refine.compare_statuses(bad, statuses)
        for i, label in ((0, "0000"), (0x102, "0102"), (65535, "ffff"),
                         (65536, "00"), (65791, "ff"), (65792, "EOF")):
            changed = bytearray(statuses)
            changed[i] = 1
            with self.assertRaisesRegex(ValueError, f"input {label}: Core 0, PE 1"):
                refine.compare_statuses(statuses, changed)

    @patch("refine.compile_sweep")
    @patch("refine.receipt.parse_image")
    def test_pair_sweep_binds_report(self, parse, compile_sweep):
        with tempfile.TemporaryDirectory() as tmp:
            binary, report = Path(tmp) / "pair.exe", Path(tmp) / "results.json"
            binary.write_bytes(b"test executable")
            artifact = receipt.digest("artifact", binary.read_bytes())
            args = ["refine.py", "pair-sweep", "aarch64", str(binary), "--report", str(report)]
            for arch, digest in [("aarch64", "other"), ("x86_64", artifact), ("aarch64", artifact)]:
                report.write_text(json.dumps(dict(architecture=arch, entries=dict(pair=dict(artifact=digest)))))
                with patch("sys.argv", args), self.assertRaisesRegex(ValueError, "differs from"):
                    refine.main()
            compile_sweep.assert_not_called()

    @patch("refine.receipt.parse_image")
    @patch("refine.compile_sweep")
    @patch("refine.subprocess.check_output")
    def test_core_suite_must_succeed_before_model_comparison(self, check_output, compile_sweep, parse):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exe, report, runner = root / "pair.exe", root / "results.json", root / "windows_pair_audit"
            exe.write_bytes(b"linked executable")
            entry = dict(artifact=receipt.digest("artifact", exe.read_bytes()))
            report.write_text(json.dumps(dict(architecture="x86_64", entries=dict(pair=entry),
                                              source_sha256=self.model_hashes())))
            args = ["refine.py", "pair-sweep", "x86_64", str(exe), "--report", str(report), "--core-runner", str(runner)]
            check_output.side_effect = RuntimeError("wrong unread suffix")
            with patch("sys.argv", args), self.assertRaisesRegex(RuntimeError, "unread suffix"):
                refine.main()
            self.assertEqual(check_output.call_args.args[0], [runner.resolve(), "--suite", report.resolve()])
            env = check_output.call_args.kwargs["env"]
            self.assertEqual((env["PATH"], env["KAMOTSU_EVIDENCE_CACHE"]), ("", "off"))
            compile_sweep.assert_not_called()

    def test_pair_input_events_and_observations(self):
        scenarios = list(refine.cases("pair", b"", 16))
        goals = {title: (config, result) for title, config, result in scenarios}
        for name, events, status in [
            ("entry", ".eof, .eof", 16),
            ("pair_00", ".byte 0, .eof", 249),
            ("pair_ff", ".byte 255, .eof", 248),
            ("pair_0000", ".byte 0, .byte 0", 0),
            ("pair_ff00", ".byte 255, .byte 0", 255),
            ("pair_00ff", ".byte 0, .byte 255", 1),
            ("pair_ffff", ".byte 255, .byte 255", 0),
            ("pair_1122", ".byte 17, .byte 34", 239),
            ("pair_807f", ".byte 128, .byte 127", 1),
            ("pair_112233", ".byte 17, .byte 34, .byte 51", 239),
            ("second_pipe_eof", ".byte 0, .error 109", 249),
        ]:
            with self.subTest(name=name):
                self.assertEqual(goals[name], (f"input := [{events}]", f"⟨[], {status}, [], []⟩"))
        self.assertEqual(goals["second_read_error"], (
            "input := [.byte 12, .error 5]", observation(b"", 1, b"read_byte: stdin read failed\n")))
        self.assertEqual(goals["second_allocation_error"], (
            "input := [.eof, .eof], failAllocationAt := some 1",
            observation(b"", 1, b"scratch_bytes allocation failed\n", [4])))

        log = [line for title, _, _ in scenarios for line in ("Except.ok 1", refine.axioms(title))]
        with self.assertRaises(ValueError):
            refine.check_entries(log, scenarios)
        refine.check_entries(log + [refine.axioms("pair_suffix")], scenarios)

    def test_release_and_audit_samples_agree(self):
        release = runpy.run_path(str(refine.ROOT / "scripts/check-windows-release.py"))
        self.assertEqual(release["FIXTURES"], refine.FIXTURES)
        for name in refine.FIXTURES:
            samples = list(release["cases"](name))
            statuses = dict(samples)
            seen = []

            def execute(kamotsu, package, core, data=b""):
                seen.append(data)
                return b"", statuses[data]

            with self.subTest(name=name), patch("receipt.reference", side_effect=execute):
                if name == "pair":
                    self.assertEqual([(data, status) for data, status, _ in refine.pair_examples()], samples)
                refine.reference(Path("kamotsu"), name, "core")
                self.assertEqual(seen, [data for data, _ in samples])

    def test_receipt_reads_only_regular_specifications_without_newline_conversion(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            here = root / "formal/native/windows"
            with patch.object(receipt, "__file__", str(here / "receipt.py")):
                for name, parent in (("codec", root / "examples"), ("pair", here / "fixtures")):
                    src = parent / name / "src"
                    src.mkdir(parents=True)
                    (src / "main.mkt").write_bytes(b"// implementation\n")
                    spec = src / "main.spec.mkt"
                    with self.assertRaisesRegex(ValueError, "missing or invalid"):
                        receipt.specifications(name)
                    spec.write_bytes(b"// boundary\r\n")
                    self.assertEqual(receipt.specifications(name), {"src/main.spec.mkt": b"// boundary\r\n"})
                    spec.unlink()
                    spec.mkdir()
                    with self.assertRaisesRegex(ValueError, "missing or invalid"):
                        receipt.specifications(name)

    def test_receipt_binds_environment_and_review_status(self):
        image = b"fixture"
        artifact = receipt.digest("artifact", image)
        base = ["E-HW", "E-OS", "E-STACK", "E-IO", "E-CC"]
        extras = {"octet": ["E-INPUT"], "workspace": ["E-WORKSPACE"], "pair": ["E-INPUT", "E-WORKSPACE"]}

        def bind(name, environment, **review):
            count = refine.FIXTURES[name]
            files, interfaces = receipt.seal_records(receipt.specifications(name))
            record = dict(
                edition="2027", sources=dict(files=files), interfaces=interfaces,
                stage="S0", package_policy=dict(verdict="pass"), package=dict(kind="bin", name=name),
                entry_points=["main::main"], core="core", environment=environment, assumptions=[],
                toolchain=dict(saniwa_profile="makoto-linear/3", build="build"),
                codegen=dict(evidence_kind="trusted-native-rebuild", reproducible=True,
                             target="x86_64-pc-windows-msvc", recipe=dict(id="cc-windows-x86_64/1")),
                artifact=dict(digest=artifact, size=len(image)),
                obligations=[dict(status="proved", axioms=[])] * count,
                summary=dict(total=count, proved=count, assumed=0, open=0))
            raw = json.dumps(record).encode()
            # Rebind the digest so a changed environment reaches the policy check.
            verdict = dict(schema="makoto.kamotsu.message.v0", kind="verify", outcome="accepted",
                           policy=receipt.STRICT, artifact=artifact, ofuda=receipt.digest("ofuda", raw), **review)
            return receipt.bind(name, count, "x86_64", image, raw, verdict)

        environments = [base] + [base + extra for extra in extras.values()]
        environments.append(base + ["E-WORKSPACE", "E-INPUT"])
        for name in refine.FIXTURES:
            expected = base + extras.get(name, [])
            self.assertEqual(bind(name, expected, reviewed=False), ("core", "build"))
            for review in ({}, {"reviewed": True}, {"reviewed": 0}):
                with self.subTest(name=name, review=review):
                    with self.assertRaisesRegex(ValueError, "verification record"):
                        bind(name, expected, **review)
            for other in environments + [expected[1:], expected + [expected[-1]]]:
                if other != expected:
                    with self.subTest(name=name, environment=other):
                        with self.assertRaisesRegex(ValueError, "environment"):
                            bind(name, other, reviewed=False)

    def test_expected_kernel_dependencies_and_termination(self):
        scenarios = list(refine.cases("workspace", b"", 36))
        good = ["Except.ok 299", refine.axioms("entry"), "Except.ok 196", refine.axioms("allocation_error")]
        self.assertEqual(refine.check_entries(good, scenarios), {"entry": 299, "allocation_error": 196})
        for log in (good[:2], good[::-1], good + ["extra"],
                    ["Except.error stopped", *good[1:]],
                    [good[0], good[1].replace("Quot.sound", "Quot.sound, sorryAx"), *good[2:]],
                    [good[0], good[1].replace("Quot.sound", "Lean.ofReduceBool"), *good[2:]]):
            with self.assertRaises(ValueError):
                refine.check_entries(log, scenarios)

    @patch("receipt.interpret")
    def test_status_requires_same_core_and_completed_run(self, run):
        source = Path("source")
        status = dict(kind="status", component="Makotoc", message="front end checked package (S0; Core id)")
        result = dict(kind="run", unknown_checks=0, exit_status=1)

        def execute(*messages):
            stderr = b"\n".join(json.dumps(m).encode() for m in messages)
            run.return_value = CompletedProcess([], 1, b"", stderr)
            return receipt.reference(Path("kamotsu"), source, "id", b"\x00")

        self.assertEqual(execute(status, result), (b"", 1))
        self.assertEqual(run.call_args.kwargs["input"], b"\x00")
        for records in ([status], [status, result, result], [status, result, dict(kind="diagnostic")],
                        [dict(status, message=status["message"].replace("id", "other")), result],
                        [status, dict(result, unknown_checks=1)], [status, dict(result, exit_status=2)]):
            with self.assertRaises(ValueError):
                execute(*records)

    def test_provenance_mode_is_explicit(self):
        command = ["refine.py", "aarch64", "--kamotsu", "compiler", "--inputs", "missing",
                   "--output", "results"]
        for args in ([], ["--run-id", "123"], ["--unsigned", "--attempt", "2"]):
            with patch("sys.argv", command + args), contextlib.redirect_stderr(io.StringIO()) as err:
                with self.assertRaises(SystemExit):
                    refine.main()
                self.assertIn("--run-id, --attempt and --commit", err.getvalue())

    def test_input_inventory_prevents_downgrade_or_substitution(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for name in refine.FIXTURES:
                for ext in ("exe", "ofuda", "json"):
                    (directory / f"{name}.{ext}").touch()
            refine.check_inventory(directory, unsigned=True)
            with self.assertRaises(ValueError):
                refine.check_inventory(directory, unsigned=False)
            (directory / "provenance.json").touch()
            refine.check_inventory(directory, unsigned=False)
            with self.assertRaises(ValueError):
                refine.check_inventory(directory, unsigned=True)
            (directory / "transfer.exe").unlink()
            (directory / "transfer.exe").mkdir()
            with self.assertRaises(ValueError):
                refine.check_inventory(directory, unsigned=False)

    @unittest.skipUnless(shutil.which("leanc"), "requires the Lean C compiler")
    def test_compiled_audit_tool_links_multiple_sources(self):
        with tempfile.TemporaryDirectory(prefix="windows audit ") as tmp:
            directory = Path(tmp)
            (directory / "A.c").write_bytes(b"int answer(void) { return 42; }\n")
            (directory / "B.c").write_bytes(b"int answer(void); int main(void) { return answer() != 42; }\n")
            tool = refine.compile_c_tool(directory, os.environ, ["A.c", "B.c"], "probe")
            self.assertTrue(tool.is_file())
            subprocess.run([tool], cwd=directory, check=True)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires the pinned Lean tools")
    def test_runtime_controls(self):
        with tempfile.TemporaryDirectory() as tmp:
            refine.prepare_toolchain(Path(tmp))
            for module in (*refine.MODEL, "RuntimeTests", "ByteOrderTests", "ClockContracts", "CoreSource",
                           *receipt.core_plan(False)["common"], "CoreSourceTests", "Reader",
                           *refine.READ_MODEL, "ReadTests",
                           "WriteTrace", "WriteGraph", "WriteIndexed",
                           *write_schedules.PROOF, "CoreWriter", "DecodeWriter", "WriterRefinement",
                           "CoreWriterTests", "WriteTests",
                           "DiagnosticPrefix", "DiagnosticGraph",
                           "DiagnosticProof", "ControlRun", "ReadControl", "RegisterUpdates", "DiagnosticTests",
                           *diagnostic_schedules.PATCH, "PairFailures", "PairCoverage", "StackUpdates", "HandleCalls", "PatchTests"):
                source = write_schedules.source(module)
                self.assertEqual(refine.compile_module(Path(tmp), module, source), [], module)
            checks = ("Windows.Source.Returns.remaining", "Windows.Writer.execute_appends",
                      "Windows.Source.evaluate_replace_unread", "Windows.Source.Reader.leaves",
                      "Windows.Source.Returns.replace_unread",
                      "Windows.Source.RefinesEntry.replace_unread",
                      "Windows.Writer.writeOutput_chunks",
                      "Windows.Writer.RefinesEntry.observed_bytes",
                      "Windows.Source.RefinesEntry.same_prefixes", "Windows.Writer.RefinesEntry.same_schedules",
                      "Windows.Writer.RefinesEntry.same_success")
            inventory = "import Reader\nimport WriterRefinement\n"
            inventory += "".join(f"#print axioms {name}\n" for name in checks)
            validations = ("Windows.CoreBytes.encode_injective", "Windows.CoreBytes.Projected.unique",
                           "Windows.Writer.decode_call_execution",
                           "Windows.Source.validate", "Windows.Writer.validate",
                           "Windows.Writer.checkTranslation_sound",
                           "Windows.Source.validatePrefixes", "Windows.Source.checkTranslation_sound",
                           "Windows.Source.Reader.validate", "Windows.Source.Reader.Validated.same_prefixes",
                           "Windows.Source.Validated.same_reads",
                           "Windows.Source.Validated.same_prefixes", "Windows.Writer.Validated.same_success",
                           "Windows.Writer.Validated.same_schedules")
            inventory += "".join(f"#print axioms {name}\n" for name in validations)
            self.assertEqual(refine.compile_module(Path(tmp), "CoreEffects", inventory),
                             [f"'{name}' depends on axioms: [propext, Quot.sound]" for name in checks] +
                             [refine.axioms(name) for name in validations])


if __name__ == "__main__":
    unittest.main()
