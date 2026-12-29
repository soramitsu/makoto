"""Cross-target checks on synthetic Windows refinement reports."""

from contextlib import redirect_stdout
from functools import lru_cache
import hashlib
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import compare_targets
import diagnostic_schedules
import scheduler
import receipt
import refine
import write_schedules

sys.path.append(str(Path(__file__).resolve().parents[1]))
from core_binding import encoded, run_checker


def digest(label):
    return "sha256:" + hashlib.sha256(label.encode()).hexdigest()


def sources(kind, entries):
    # Keep the original two-part inventories independent of the verifier.
    fixture = Path(__file__).with_name("report_checks") / "module-names.json"
    names = json.loads(fixture.read_bytes())[kind]
    if kind != "entries" and any(row["frames"] != 37 for row in entries.values()):
        raise ValueError("the module fixture covers 37 frames per schedule")
    files = {f"{m}.lean": refine.module_path(m).read_bytes() for m in names["static"]}
    files.update({f"{m}.lean": m.encode() for m in names["generated"]})
    return files


def hashes(files):
    return {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}


def report(arch, signed=False):
    origin = {"unsigned": True}
    if signed:
        origin = receipt.producer_identity(arch, 123, 2, "a" * 64)
        origin["manifest_sha256"] = hashlib.sha256(arch.encode()).hexdigest()
    entries = {}
    steps = 20 if arch == "x86_64" else 30
    for name, count in refine.FIXTURES.items():
        status = {"pair": 16, "octet": 77, "workspace": 36}.get(name, 0)
        output = b"" if status else b"first\nsecond\n"
        entries[name] = dict(
            core=digest(name), obligations=count, toolchain=digest(arch),
            ofuda=digest(f"{arch}/{name}.ofuda"), artifact=digest(f"{arch}/{name}.exe"),
            stdout_hex=output.hex(), exit_status=status,
            reference_cases={"octet": 257, "pair": len(refine.PAIR_INPUTS)}.get(name, 1),
            steps={title: steps for title, _, _ in refine.cases(name, output, status)})
    return dict(architecture=arch, provenance=origin, entries=entries, mutations=True,
                source_sha256=hashes(sources("entries", entries)),
                read_theorems={"octet": "octet_read_entry", "pair": "pair_read_entry"},
                stream_theorems={"octet": "stream_entry", "pair": "pair_stream_entry"})


class ComparisonTests(unittest.TestCase):
    @patch("receipt.bind")
    def test_rebind_archive_to_the_verified_exports(self, bind):
        parent = report("x86_64")
        with tempfile.TemporaryDirectory() as tmp:
            args = SimpleNamespace(inputs=Path(tmp), unsigned=True)
            root = args.inputs / "x86_64"
            root.mkdir()
            for name, record in parent["entries"].items():
                (root / f"{name}.exe").write_bytes(b"binary")
                (root / f"{name}.ofuda").write_bytes(b"certificate")
                (root / f"{name}.json").write_text(json.dumps(
                    dict(artifact=record["artifact"], ofuda=record["ofuda"])))
            bind.side_effect = lambda name, *_: (digest(name), digest("x86_64"))

            def check():
                compare_targets.check_inputs(args, "x86_64", parent)

            check()
            self.assertEqual(bind.call_count, len(refine.FIXTURES))
            for key in ("core", "toolchain", "artifact", "ofuda"):
                with patch.dict(parent["entries"]["mask"], {key: digest("changed")}), self.assertRaisesRegex(
                        ValueError, "mask"):
                    check()
            with patch.dict(parent, provenance=report("x86_64", True)["provenance"]), self.assertRaisesRegex(
                    ValueError, "producer"):
                check()
            (root / "mask.json").unlink()
            with self.assertRaisesRegex(ValueError, "inventory"):
                check()

    def test_program_literal_binds_target_length_and_actual_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Example.lean"
            binary = b"MZ\x00\xff\x00"
            artifact = receipt.digest("artifact", binary)
            good = refine.program("aarch64", binary)
            path.write_text(good)
            compare_targets.check_program(path, "aarch64", artifact)
            for bad in (good.replace("true", "false"), good.replace(" 5 ", " 4 "),
                        good.replace("ff", "fe"), good + good, ""):
                path.write_text(bad)
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    compare_targets.check_program(path, "aarch64", artifact)

    @patch("refine.receipt.parse_image")
    def test_entry_proof_requires_the_claimed_observation_and_theorem(self, parse):
        binary = b"synthetic PE"
        entry = dict(artifact=receipt.digest("artifact", binary), stdout_hex="41", exit_status=0)
        _, code = refine.entry_proof("x86_64", binary, "ledger", b"A", 0, True)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Ledger.lean"
            path.write_bytes(code.encode())

            def check():
                compare_targets.check_entry(path, "x86_64", "ledger", entry, True)

            check()
            for field, value in (("stdout_hex", "42"), ("exit_status", 1)):
                with patch.dict(entry, {field: value}), self.assertRaisesRegex(ValueError, "ledger"):
                    check()
            path.write_bytes(code.split("theorem entry")[0].encode())
            with self.assertRaisesRegex(ValueError, "ledger"):
                check()

    def test_identical_wrong_entry_claims_fail(self):
        for name, field, value in (("pair", "exit_status", 17), ("workspace", "exit_status", 0),
                                   ("octet", "stdout_hex", "00"), ("mask", "exit_status", False),
                                   ("octet", "obligations", True), ("ledger", "reference_cases", True)):
            x86, arm = report("x86_64"), report("aarch64")
            x86["entries"][name][field] = arm["entries"][name][field] = value
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, name):
                compare_targets.check_pair(x86, arm)

    @patch("compare_targets.check_table")
    def test_reconstruct_writer_generator_and_observations(self, table):
        inputs = {name: name.encode() for name in write_schedules.CHUNKS}
        entries = {name: {"chunks": [[65], [66]]} for name in inputs}
        images = {name: (inputs[name], entries[name]["chunks"]) for name in inputs}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sources = {"WriterMain": write_schedules.generator_source(images, "x86_64")}
            for name, (binary, rows) in images.items():
                _, mixed = write_schedules.mixed_proof("x86_64", name, binary, rows)
                _, _, outputs = write_schedules.output_proof(name, rows)
                sources[name.capitalize() + "Mixed"] = mixed
                sources[name.capitalize() + "Writes"] = outputs
            for module, code in sources.items():
                (root / f"{module}.lean").write_bytes(code.encode())

            def check():
                compare_targets.check_controls(root, "x86_64", inputs, dict(entries=entries), True)

            check()
            self.assertEqual(table.call_count, len(inputs))
            for module, before, after in (("WriterMain", "pe_mask", "pe_codec"),
                                          ("MaskMixed", ".limit 1", ".limit 0"),
                                          ("TransferWrites", "[65, 66]", "[66, 65]")):
                path = root / f"{module}.lean"
                path.write_bytes(sources[module].replace(before, after).encode())
                with self.subTest(module=module), self.assertRaisesRegex(ValueError, module):
                    check()
                path.write_bytes(sources[module].encode())

    def test_sweep_checks_every_status_and_both_fallbacks(self):
        statuses = bytearray((x - y) % 256 for x in range(256) for y in range(256))
        statuses.extend((x - 7) % 256 for x in range(256))
        statuses.append(16)
        compare_targets.check_statuses(statuses)
        with self.assertRaises(ValueError):
            compare_targets.check_statuses(statuses[:-1])
        for index in (0, 65535, 65536, 65791, 65792):
            changed = statuses.copy()
            changed[index] ^= 1
            with self.assertRaisesRegex(ValueError, str(index)):
                compare_targets.check_statuses(changed)

    def test_matching_reports_cannot_omit_reference_runs(self):
        for field, changed in (("reference_cases", 1), ("toolchain", "other")):
            x86, arm = report("x86_64"), report("aarch64")
            x86["entries"]["pair"][field] = arm["entries"]["pair"][field] = changed
            with self.assertRaises(ValueError):
                compare_targets.check_pair(x86, arm)
        x86, arm = report("x86_64"), report("aarch64")
        arm["entries"]["octet"]["steps"]["entry"] = 0
        with self.assertRaises(ValueError):
            compare_targets.check_pair(x86, arm)

    def entry_archive(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        manifest = report("x86_64")
        (root / "lean-toolchain").write_bytes((refine.ROOT / "formal/lean/lean-toolchain").read_bytes())
        for name, data in sources("entries", manifest["entries"]).items():
            (root / name).write_bytes(data)
        (root / "results.json").write_text(json.dumps(manifest))
        return root, manifest

    def test_archive_binds_the_proof_sources(self):
        root, manifest = self.entry_archive()
        raw = (root / "results.json").read_bytes()
        self.assertEqual(compare_targets.read_report(root), (manifest, hashlib.sha256(raw).hexdigest()))
        proof = root / "PairContract.lean"
        proof.write_bytes(b"")
        with self.assertRaises(ValueError):
            compare_targets.read_report(root)
        proof.unlink()
        with self.assertRaises(ValueError):
            compare_targets.read_report(root)

    def test_manifest_cannot_omit_proofs_or_replace_shared_sources(self):
        for name in ("Bytes248.lean", "Pair.lean", "Stream.lean", "OutputTests.lean", "PairContract.lean"):
            with self.subTest(name=name):
                root, manifest = self.entry_archive()
                if name == "PairContract.lean":
                    (root / name).write_bytes(b"")
                    manifest["source_sha256"][name] = hashlib.sha256(b"").hexdigest()
                else:
                    (root / name).unlink()
                    del manifest["source_sha256"][name]
                (root / "results.json").write_text(json.dumps(manifest))
                with self.assertRaisesRegex(ValueError, name):
                    compare_targets.check_pair(compare_targets.read_report(root)[0], report("aarch64"))

    def test_archive_requires_the_pinned_toolchain(self):
        root, _ = self.entry_archive()
        pin = root / "lean-toolchain"
        pin.write_bytes(b"leanprover/lean4:nightly\n")
        with self.assertRaisesRegex(ValueError, "toolchain"):
            compare_targets.read_report(root)
        pin.unlink()
        with self.assertRaisesRegex(ValueError, "toolchain"):
            compare_targets.read_report(root)

    def schedule_reports(self):
        parent = report("x86_64")
        writes, diagnostics = {}, {}
        for name, lengths in write_schedules.CHUNKS.items():
            entry = parent["entries"][name]
            entry["stdout_hex"] = "61" * sum(lengths)
            writes[name] = dict(artifact=entry["artifact"], chunks=[[97] * n for n in lengths],
                                frames=write_schedules.PART + 1, responses=80, theorem=name + "_writes",
                                success_theorem=name + "_successful_writes", mixed_theorem=name + "_mixed_writes")
        for case, (name, trigger, message, live) in diagnostic_schedules.CASES.items():
            diagnostics[case] = dict(artifact=parent["entries"][name]["artifact"], trigger=trigger,
                                     live=live, message_hex=message.hex(), frames=write_schedules.PART + 1, responses=80,
                                     theorem=case + "_diagnostic")
        for kind, entries in (("writes", writes), ("diagnostics", diagnostics)):
            modules = hashes(sources(kind, entries))
            schedules = dict(architecture="x86_64", report_sha256="parent", entries=entries, source_sha256=modules)
            schedules["release_theorems"] = receipt.core_plan(kind == "writes")["release"]
            schedules["contract_theorems"] = receipt.core_plan(kind == "writes")["contract"]
            if kind == "writes":
                schedules["core_theorems"] = {name: name + "_core" for name in entries}
            else:
                schedules["core_theorems"] = dict(octet="octet_core", pair="pair_core", workspace="workspace_core")
                schedules["controls"] = dict(workspace="workspace_all", octet="octet_all",
                                             octet_read="octet_read_fatal", pair_first_read="pair_first_read_fatal",
                                             pair_second_read="pair_second_read_fatal",
                                             pair="pair_normal", pair_all="pair_all",
                                             pair_first_alloc="pair_first_alloc_failure",
                                             pair_second_alloc="pair_second_alloc_failure")
            yield parent, kind, schedules

    def test_schedule_modules_match_cases_and_graph_sizes(self):
        for parent, kind, schedules in self.schedule_reports():
            modules = schedules["source_sha256"]
            part = write_schedules.PART

            def check():
                compare_targets.check_schedules(parent, "parent", kind, schedules)

            check()
            with patch.dict(schedules["release_theorems"], clear=True), self.assertRaisesRegex(ValueError, "byte"):
                check()
            with patch.dict(schedules["contract_theorems"], clear=True), self.assertRaisesRegex(ValueError, "contract"):
                check()
            if kind == "diagnostics":
                required = ("PairAll", "OctetAll", "WorkspaceAll", "CorePrograms", "PairFirstAllocBytePipe",
                            "PairSecondReadByteFatal", f"PairSecondReadStablePart{part}", f"OctetReadPart{part}")
                static = "HandleCalls.lean"
            else:
                required = (f"MaskPart{part}", "CodecMixed", "TransferWrites", "LedgerGraph")
                static = "WriteGenerator.lean"
            for module in required:
                with self.subTest(module=module), patch.dict(modules), self.assertRaisesRegex(ValueError, module):
                    del modules[f"{module}.lean"]
                    check()
            with patch.dict(modules, {static: "0" * 64}), self.assertRaisesRegex(ValueError, static):
                check()
            with patch.dict(modules, {"Extra.lean": "0" * 64}), self.assertRaisesRegex(ValueError, "Extra"):
                check()
            result = next(iter(schedules["entries"].values()))
            for frames in (part, 10 ** 50):
                with patch.dict(result, frames=frames), self.assertRaisesRegex(ValueError, "Part"):
                    check()

    def test_tables_bind_counts_ranges_and_conclusions(self):
        binary = b"synthetic PE"
        frames, links = ["first", "last"], [[1, 1, 1], []]
        for _, kind, schedules in self.schedule_reports():
            writers = kind == "writes"
            case = "mask" if writers else "pair_second_alloc"
            module = "Mask" if writers else "PairSecondAlloc"
            entry = schedules["entries"][case]
            entry.update(artifact=receipt.digest("artifact", binary), frames=2, responses=3)
            part = module + "Part0"
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                if writers:
                    data = write_schedules.graph_data("x86_64", binary, entry["chunks"], frames)
                    (root / "MaskMixed.lean").write_bytes(refine.program("x86_64", binary).encode())
                    code, names = write_schedules.graph_part(module, 2, 0, links)
                    result = root / "MaskGraph.lean"
                    joined = write_schedules.graph_join([part], names)
                else:
                    _, fields, message, live = diagnostic_schedules.CASES[case]
                    data = diagnostic_schedules.diagnostic_data(
                        module, "x86_64", binary, fields, message, live, frames)
                    code, names = diagnostic_schedules.diagnostic_part(module, 2, 0, links)
                    result = root / "PairSecondAllocResult.lean"
                    joined = diagnostic_schedules.diagnostic_join(module, [part], names, 2, entry["theorem"])
                (root / f"{module}Data.lean").write_bytes(data.encode())
                source = root / f"{part}.lean"
                source.write_bytes(code.encode())
                result.write_bytes(joined.encode())

                def check():
                    compare_targets.check_table(root, "x86_64", case, entry, writers)

                check()
                for field, changed in (("frames", 3), ("responses", 1),
                                       ("chunks", [[1]]) if writers else ("live", [])):
                    with patch.dict(entry, {field: changed}), self.assertRaisesRegex(ValueError, case):
                        check()
                for changed in (code.replace("[1, 1, 1]", "[1, 2, 1]"), code.replace("start := 0", "start := 1")):
                    source.write_bytes(changed.encode())
                    with self.assertRaisesRegex(ValueError, part):
                        check()
                source.write_bytes(code.encode())
                result.write_bytes(b"")
                with self.assertRaisesRegex(ValueError, case):
                    check()

    def test_schedule_results_belong_to_the_expected_entry_proofs(self):
        for parent, kind, schedules in self.schedule_reports():
            def check():
                compare_targets.check_schedules(parent, "parent", kind, schedules)

            check()
            if kind == "diagnostics":
                with patch.dict(schedules["controls"]), self.assertRaises(ValueError):
                    del schedules["controls"]["pair_all"]
                    check()
                with patch.dict(schedules["core_theorems"]), self.assertRaises(ValueError):
                    del schedules["core_theorems"]["workspace"]
                    check()
            for key, value in (("report_sha256", "other"), ("architecture", "aarch64"),
                               ("source_sha256", {}), ("entries", {})):
                with patch.dict(schedules, {key: value}), self.subTest(kind=kind, key=key), self.assertRaises(ValueError):
                    check()
            result = next(iter(schedules["entries"].values()))
            for key in result:
                with patch.dict(result, {key: None}), self.subTest(kind=kind, key=key), self.assertRaises(ValueError):
                    check()

    def test_target_specific_digests_and_step_counts_may_differ(self):
        for signed in (False, True):
            with self.subTest(signed=signed):
                x86, arm = report("x86_64", signed), report("aarch64", signed)
                self.assertIsNone(compare_targets.check_pair(x86, arm))

    def test_counts_are_positive_integers_and_mask_has_two_lines(self):
        x86, arm = report("x86_64"), report("aarch64")
        steps = x86["entries"]["octet"]["steps"]
        with patch.dict(steps, entry=10 ** 26):
            compare_targets.check_pair(x86, arm)
        for value in (True, False, -1, 1.5):
            with self.subTest(value=value), patch.dict(steps, entry=value), self.assertRaises(ValueError):
                compare_targets.check_pair(x86, arm)
        for target in (x86, arm):
            target["entries"]["mask"]["stdout_hex"] = b"one line\n".hex()
        with self.assertRaisesRegex(ValueError, "mask"):
            compare_targets.check_pair(x86, arm)

    def test_final_byte_and_write_boundary_are_both_bound(self):
        parent, kind, schedule = next(self.schedule_reports())
        chunks = schedule["entries"]["mask"]["chunks"]
        self.assertEqual(kind, "writes")
        chunks[-1][-1] += 1
        with self.assertRaisesRegex(ValueError, "mask"):
            compare_targets.check_schedules(parent, "parent", kind, schedule)
        chunks[-1][-1] -= 1
        chunks[-1].insert(0, chunks[-2].pop())
        with self.assertRaisesRegex(ValueError, "mask"):
            compare_targets.check_schedules(parent, "parent", kind, schedule)

    def test_shared_entry_fields_must_agree(self):
        x86 = report("x86_64")
        for key, value in [("core", digest("other")), ("stdout_hex", "00"), ("exit_status", 17),
                           ("obligations", 11), ("reference_cases", 9)]:
            arm = report("aarch64")
            arm["entries"]["pair"][key] = value
            with self.subTest(field=key), self.assertRaises(ValueError):
                compare_targets.check_pair(x86, arm)

    def test_complete_fixtures_and_scenarios(self):
        x86, arm = report("x86_64"), report("aarch64")
        steps = arm["entries"]["pair"]["steps"]
        steps["other"] = steps.pop("second_read_error")
        with self.assertRaises(ValueError):
            compare_targets.check_pair(x86, arm)
        arm = report("aarch64")
        del arm["entries"]["workspace"]
        with self.assertRaises(ValueError):
            compare_targets.check_pair(x86, arm)
        del x86["entries"]["workspace"]
        with self.assertRaises(ValueError):
            compare_targets.check_pair(x86, arm)

    def test_matching_reports_still_require_full_coverage(self):
        for key, value in [("mutations", False), ("read_theorems", {}), ("stream_theorems", {})]:
            x86, arm = report("x86_64"), report("aarch64")
            x86[key] = arm[key] = value
            with self.subTest(field=key), self.assertRaises(ValueError):
                compare_targets.check_pair(x86, arm)
        x86, arm = report("x86_64"), report("aarch64")
        x86["entries"]["pair"]["obligations"] = arm["entries"]["pair"]["obligations"] = 11
        with self.assertRaises(ValueError):
            compare_targets.check_pair(x86, arm)

    def test_wrong_architecture_or_mixed_trust(self):
        with self.assertRaises(ValueError):
            compare_targets.check_pair(report("x86_64"), report("x86_64"))
        for signed in (False, True):
            with self.subTest(first_signed=signed), self.assertRaises(ValueError):
                compare_targets.check_pair(report("x86_64", signed), report("aarch64", not signed))

    def test_same_attested_build_required(self):
        x86 = report("x86_64", signed=True)
        for key, value in [("attempt", "3"), ("run_id", "124"), ("commit", "a" * 40),
                           ("commit", "a" * 63 + "b"), ("arch", "x86_64")]:
            arm = report("aarch64", signed=True)
            arm["provenance"][key] = value
            with self.subTest(field=key), self.assertRaises(ValueError):
                compare_targets.check_pair(x86, arm)


def diagnostic_check(**data):
    return json.loads(run_checker("windows/diagnostic_cases", [], [encoded(data)]))


PE_TARGETS = ("x86_64", "aarch64")
PE_BASE = 0x140000000
INPUT_APIS = ("ReadFile", "GetLastError")
WORKSPACE_APIS = ("HeapAlloc", "HeapFree", "GetProcessHeap")
IMPORT_SETS = ((), INPUT_APIS, WORKSPACE_APIS, INPUT_APIS + WORKSPACE_APIS)


@lru_cache(maxsize=1)
def pe_fixtures():
    raw = json.loads(run_checker("windows/pe_cases", [], [encoded({})]))
    return {arch: {name: bytes.fromhex(data) for name, data in cases.items()}
            for arch, cases in raw.items()}


def images_for(arch):
    cases = pe_fixtures()[arch]
    return {"pair": cases["imports_5"], "workspace": cases["imports_3"], "octet": cases["imports_2"]}


def lean_controls():
    loaded = []
    for arch in PE_TARGETS:
        for extra in IMPORT_SETS:
            image = pe_fixtures()[arch][f"imports_{len(extra)}"]
            result = receipt.parse_image(image, arch)
            loaded.append({k: result[k] for k in ("entry", "code", "pointers", "data")})
    data = encoded(dict(prelude=refine.PRELUDE, loaded=loaded))
    return run_checker("windows/pe_cases", [], [data]).decode()


class PETests(unittest.TestCase):
    def test_initialized_bytes_and_loader_slots(self):
        for arch in PE_TARGETS:
            image = pe_fixtures()[arch]["imports_0"]
            loaded = receipt.parse_image(image, arch)
            self.assertEqual(loaded["entry"], PE_BASE + 0x1000)
            self.assertEqual((loaded["code"], bytes.fromhex(loaded["bytes"])), (loaded["entry"], image[512:516]))
            self.assertEqual(loaded["data"][0], [PE_BASE + 0x2000, image[1024:1432].hex()])
            self.assertEqual(dict(loaded["pointers"]), {
                PE_BASE + 0x2000: PE_BASE + 0x3000, PE_BASE + 0x2080: "ExitProcess",
                PE_BASE + 0x2088: "GetStdHandle", PE_BASE + 0x2090: "WriteFile",
            })

    def test_complete_input_and_workspace_imports(self):
        for arch in PE_TARGETS:
            for extra in IMPORT_SETS[1:]:
                loaded = receipt.parse_image(pe_fixtures()[arch][f"imports_{len(extra)}"], arch)
                for index, name in enumerate(extra):
                    self.assertEqual(dict(loaded["pointers"])[PE_BASE + 0x2098 + index * 8], name)
                if "ReadFile" in extra:
                    self.assertEqual(dict(loaded["pointers"])[PE_BASE + 0x2008], PE_BASE + 0x3008)

    def test_reject_malformed_layout_and_loader_writes(self):
        valid = {f"imports_{len(extra)}" for extra in IMPORT_SETS}
        for arch in PE_TARGETS:
            cases = pe_fixtures()[arch]
            self.assertEqual(len(cases.keys() - valid), 28)
            for label in sorted(cases.keys() - valid):
                with self.subTest(arch=arch, mutation=label), self.assertRaises(ValueError):
                    receipt.parse_image(cases[label], arch)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "Lean toolchain unavailable")
    def test_lean_loader(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            refine.prepare_toolchain(directory)
            for module in refine.MODEL:
                source = (refine.HERE / f"{module}.lean").read_text(encoding="utf-8")
                refine.compile_module(directory, module, source)
                if module == "PE":
                    break
            refine.compile_module(directory, "PEControls", lean_controls())
            for arch in PE_TARGETS:
                with self.subTest(arch=arch):
                    binary = images_for(arch)["pair"]
                    image = receipt.parse_image(binary, arch)
                    source = ("import Lean\nimport PE\n" + refine.PRELUDE
                              + refine.program(arch, binary))
                    # Replace the fixture's RET with an unsupported instruction.
                    # Prove disagreement at the entry, avoiding a comparison of
                    # the entire instruction fetch functions on open arguments.
                    trap = bytes(4) if arch == "aarch64" else b"\xcc"
                    changed = binary[:512] + trap + binary[512 + len(trap):]
                    control = refine.program(arch, changed, "edited") + """
def decodesEntry (file : Option Image) : Bool :=
  file.any fun p => (p.code p.entry).isSome

theorem changed_code : edited ≠ some parsed := by
  have h : decodesEntry edited ≠ decodesEntry (some parsed) := by decide +kernel
  exact fun eq => h (congrArg decodesEntry eq)
"""
                    refine.compile_module(directory, "Loaded", source + refine.parsed_image(arch, image) + control)
                    # Move only the proposed entry. The raw file is unchanged.
                    image["entry"] += 4
                    with self.assertRaisesRegex(ValueError, "declaration type mismatch, 'parsed_eq'"):
                        refine.compile_module(directory, "Moved", source + refine.parsed_image(arch, image))


class DiagnosticComparisonTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = diagnostic_check(part=write_schedules.PART)

    def setUp(self):
        self.assertEqual(self.plan["modules"].keys(), diagnostic_schedules.CASES.keys())
        self.graphs = dict.fromkeys(self.plan["modules"], self.plan["normal"])

    def test_control_sources_cover_every_arrival_and_stability_range(self):
        self.graphs.update(dict.fromkeys(self.plan["special"], self.plan["boundary"]))
        for arch in PE_TARGETS:
            modules = diagnostic_schedules.control_sources(arch, images_for(arch), self.graphs)
            self.assertTrue(diagnostic_check(arch=arch, part=write_schedules.PART, sources=modules))
            with self.subTest(arch=arch), self.assertRaises(ValueError):
                diagnostic_check(arch=arch, part=write_schedules.PART, sources=dict(modules, PairAll=""))

    def test_changed_pair_image_affects_every_parsed_pair_proof(self):
        for arch in PE_TARGETS:
            images = images_for(arch)
            before = diagnostic_schedules.control_sources(arch, images, self.graphs)
            images["pair"] = images["octet"]
            after = diagnostic_schedules.control_sources(arch, images, self.graphs)
            self.assertTrue(diagnostic_check(change="image", before=before, after=after))

    def test_controls_use_the_corresponding_diagnostic_table(self):
        images = images_for("x86_64")
        before = diagnostic_schedules.control_sources("x86_64", images, self.graphs)
        for case, key in self.plan["tables"].items():
            tables = {**self.graphs, case: self.plan[key]}
            after = diagnostic_schedules.control_sources("x86_64", images, tables)
            with self.subTest(case=case):
                self.assertTrue(diagnostic_check(change=case, before=before, after=after))

    def test_missing_rows_or_ambiguous_terminals_fail(self):
        images = images_for("x86_64")
        for case in self.graphs:
            changed = self.graphs.copy()
            del changed[case]
            with self.subTest(case=case), self.assertRaises(ValueError):
                diagnostic_schedules.control_sources("x86_64", images, changed)
            changed[case] = self.plan["incomplete"]
            with self.subTest(case=case), self.assertRaises(ValueError):
                diagnostic_schedules.control_sources("x86_64", images, changed)
        self.graphs["pair_second_read"] = self.plan["ambiguous"]
        with self.assertRaisesRegex(ValueError, "final responses"):
            diagnostic_schedules.control_sources("x86_64", images, self.graphs)

    def test_archive_comparison_rejects_substituted_proofs(self):
        arch, images = "x86_64", images_for("x86_64")
        modules = diagnostic_schedules.control_sources(arch, images, self.graphs)
        entries = {}
        for case, module in self.plan["modules"].items():
            name, trigger, message, live = diagnostic_schedules.CASES[case]
            binary = images[name]
            frames, links = self.graphs[case]
            size, title = len(frames), case + "_diagnostic"
            entries[case] = dict(artifact=receipt.digest("artifact", binary), trigger=trigger,
                                 message_hex=message.hex(), live=live, theorem=title,
                                 frames=size, responses=sum(map(len, links)))
            modules[module + "Data"] = diagnostic_schedules.diagnostic_data(
                module, arch, binary, trigger, message, live, frames)
            part = module + "Part0"
            modules[part], ranges = diagnostic_schedules.diagnostic_part(module, size, 0, links)
            modules[module + "Result"] = diagnostic_schedules.diagnostic_join(module, [part], ranges, size, title)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, code in modules.items():
                (root / f"{name}.lean").write_bytes(code.encode())
            compare_targets.check_controls(root, arch, images, dict(entries=entries), False)
            for name, changed in diagnostic_check(substitute=modules).items():
                path = root / f"{name}.lean"
                path.write_bytes(changed.encode())
                with self.subTest(module=name), self.assertRaisesRegex(ValueError, name):
                    compare_targets.check_controls(root, arch, images, dict(entries=entries), False)
                path.write_bytes(modules[name].encode())


class NativeIOTests(unittest.TestCase):
    @staticmethod
    def cases():
        return {f"{name}:{source}:{denied or ''}": [status, out.decode(), err.decode()]
                for name, source, denied, (status, out, err) in scheduler.native_cases()}

    def test_read_and_write_responses(self):
        cases = self.cases()
        self.assertEqual(len(diagnostic_check(responses=cases)), 6)
        cases["octet:empty:"][0] += 1
        with self.assertRaises(ValueError):
            diagnostic_check(responses=cases)

    def test_unbound_or_changed_images_and_inexact_traces_fail(self):
        runs = diagnostic_check(responses=self.cases())
        for error, changed in runs:
            with (self.subTest(error=error, changed=changed), tempfile.TemporaryDirectory() as tmp,
                  patch("scheduler.kernel32"), patch("scheduler.receipt.parse_image"),
                  patch("scheduler.receipt.bind") as bind, patch("scheduler.observe") as observe,
                  redirect_stdout(io.StringIO())):
                directory = Path(tmp)
                for name in refine.FIXTURES:
                    (directory / f"{name}.exe").write_bytes(b"synthetic")
                    (directory / f"{name}.ofuda").write_bytes(b"synthetic")
                    (directory / f"{name}.json").write_bytes(b"{}")

                def producer(name, *_):
                    if error == "changed executable" and name == "octet":
                        (directory / "octet.exe").write_bytes(b"changed")
                    return "core", name if error == "mixed" else "build"

                bind.side_effect = producer
                expected = [result for *_, result in scheduler.native_cases()]
                if changed:
                    status, out, err = changed
                    expected[0] = status, out.encode(), err.encode()
                observe.side_effect = expected
                if error:
                    with self.assertRaisesRegex(ValueError, error):
                        scheduler.check_native("x86_64", directory)
                    if not changed:
                        observe.assert_not_called()
                else:
                    scheduler.check_native("x86_64", directory)
                    self.assertEqual(observe.call_count, len(expected))


if __name__ == "__main__":
    unittest.main()
