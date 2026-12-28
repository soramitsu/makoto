"""Replay scheduler, file publication and COFF controls on any audit host."""

from functools import lru_cache
import json
from pathlib import Path, PureWindowsPath
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

import refine
import scheduler

sys.path.append(str(Path(__file__).resolve().parents[1]))
from core_binding import encoded, run_checker


@lru_cache(maxsize=1)
def io_cases():
    # The native probe supplies its expectations. Makoto derives the
    # independent Lean examples and the observations sent back to the probe.
    files = scheduler.expectations("files")
    data = encoded({"files": files, "histories": scheduler.expectations("histories")})
    return json.loads(run_checker("windows/io_cases", [], [data]))


class IOTests(unittest.TestCase):
    def test_histories(self):
        cases = io_cases()
        self.assertEqual((len(cases["valid"]), len(cases["invalid"])), (59, 924))
        for wire in cases["valid"]:
            scheduler.check_histories(wire.encode("ascii"))
        for i, wire in enumerate(cases["invalid"]):
            with self.subTest(edit=i), self.assertRaises(ValueError):
                scheduler.check_histories(wire.encode("ascii"))

    def test_walk_preserves_unicode_and_path_spelling(self):
        root = PureWindowsPath(r"C:\Users\tests\一\walk")
        base = root.as_posix()
        rows = scheduler.expectations("walk", base=base, native=str(root / "real" / "雪"))
        paths = {path: (a, b) for path, a, b in rows}
        self.assertEqual((len(rows), len(paths)), (22, 22))
        for path in (f"{base}/real/雪", str(root / "real" / "雪"), f"{base[2:]}/real/雪"):
            self.assertEqual(paths[path], (1, -20))
        self.assertEqual(paths[f"{base}/junction/雪"], (-40, -40))
        self.assertEqual(paths[f"{base}/real/雪:stream"], (-22, -22))

    def test_publication_checker_requires_fresh_linked_files(self):
        def child(args, *, cwd, timeout):
            step = int(args[1])
            data = cwd / "d"
            if step not in (6, 7):
                (data / "tmp").write_bytes(b"ma" if step == 0 else b"makoto")
            if step in (4, 5, 9):
                (data / "live").hardlink_to(data / "tmp")
            if step in (6, 7):
                (data / "live").write_bytes(b"makoto")
            return scheduler.subprocess.CompletedProcess(args, 20000 + step)

        with tempfile.TemporaryDirectory() as tmp, patch.object(scheduler, "publication_child", side_effect=child):
            scheduler.check_publication("probe", Path(tmp))

    def test_publication_checker_rejects_wrong_bytes_and_copies(self):
        names = ("changed", "early", "copy", "exit")
        for name, steps in zip(names, io_cases()["defects"], strict=True):
            def child(args, *, cwd, timeout):
                status, stage, live, linked = steps[int(args[1])]
                data = cwd / "d"
                if stage is not None:
                    (data / "tmp").write_bytes(bytes(stage))
                if linked:
                    (data / "live").hardlink_to(data / "tmp")
                elif live is not None:
                    (data / "live").write_bytes(bytes(live))
                return scheduler.subprocess.CompletedProcess(args, status)

            with (self.subTest(defect=name), tempfile.TemporaryDirectory() as tmp,
                  patch.object(scheduler, "publication_child", side_effect=child),
                  self.assertRaisesRegex(ValueError, "publication")):
                scheduler.check_publication("probe", Path(tmp))

    def replay(self, module):
        cases = io_cases()
        code = refine.module_path(module).read_text(encoding="utf-8") + cases[module]
        with tempfile.TemporaryDirectory() as tmp:
            refine.prepare_toolchain(Path(tmp))
            self.assertEqual(refine.compile_module(Path(tmp), module, code), cases[module + "Log"])

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires pinned Lean")
    def test_file_proofs(self):
        self.replay("FileIO")

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires pinned Lean")
    def test_scheduler(self):
        self.replay("Scheduler")


@lru_cache(maxsize=1)
def coff_cases():
    # Read the original sections from Lean. The Makoto fixture generator
    # supplies an independent layout for both COFF readers to check.
    sections = {}
    for arch in scheduler.MACHINES:
        clock = scheduler.clock_sections(arch)
        sections[arch] = [clock[name].hex() for name in scheduler.CLOCKS.values()]
        sections[arch].append(scheduler.yield_section(arch).hex())
    return json.loads(run_checker("windows/coff_cases", [], [encoded(sections)]))


class ClockTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires pinned Lean")
    def test_clock_instructions(self):
        names = ["Windows.ClockMachine." + key for key in scheduler.CLOCKS]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            refine.prepare_toolchain(root)
            for module in (*refine.MODEL, "Packed", "FieldRules", "Symbolic", "ClockContracts"):
                source = refine.module_path(module).read_text(encoding="utf-8")
                self.assertEqual(refine.compile_module(root, module, source), [], module)
            source = refine.module_path("ClockMachine").read_text(encoding="utf-8")
            controls = coff_cases()["clock_lean"]
            self.assertEqual(controls.count("example : codeSection "), 6)
            self.assertEqual(refine.compile_module(root, "ClockMachine", source + controls),
                             [refine.axioms(name) for name in names])

    def test_complete_sections(self):
        for arch, count in (("x86_64", 144), ("aarch64", 185)):
            row = coff_cases()[arch]
            data = bytes.fromhex(row["clock"])
            scheduler.check_object("clocks", arch, data)
            self.assertEqual(len(row["edits"]), count)
            self.assertEqual(len(set(row["edits"])), count)
            for offset in row["edits"]:
                changed = bytearray(data)
                changed[offset] ^= 1
                with self.subTest(arch=arch, offset=offset), self.assertRaises(ValueError):
                    scheduler.check_object("clocks", arch, bytes(changed))

    def test_wrong_import_and_context(self):
        for arch, other in (("x86_64", "aarch64"), ("aarch64", "x86_64")):
            row = coff_cases()[arch]
            self.assertEqual(len(set(row["bad"])), 3)
            for bad in row["bad"]:
                with self.assertRaises(ValueError):
                    scheduler.check_object("clocks", arch, bytes.fromhex(bad))
            with self.assertRaises(ValueError):
                scheduler.check_object("clocks", other, bytes.fromhex(row["clock"]))


class MachineTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires pinned Lean")
    def test_permits(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            refine.prepare_toolchain(root)
            for name in ("Windows", "Arm64", "X86", "Raw", "Scheduler"):
                source = refine.module_path(name).read_text(encoding="utf-8")
                self.assertEqual(refine.compile_module(root, name, source), [], name)
            source = refine.module_path("SchedulerMachine").read_text(encoding="utf-8")
            controls = coff_cases()["scheduler_lean"]
            self.assertEqual(controls.count("example : codeSection "), 2)
            names = ["Windows.SchedulerMachine." + name for name in ("checked", "permits", "interleaved")]
            self.assertEqual(refine.compile_module(root, "SchedulerMachine", source + controls),
                             [f"'{name}' depends on axioms: [propext, Quot.sound]" for name in names])

    def test_object(self):
        for arch, count in (("x86_64", 102), ("aarch64", 134)):
            row = coff_cases()[arch]
            data, table = bytes.fromhex(row["scheduler"]), row["table"]
            self.assertEqual(scheduler.check_object("machine", arch, data), count)
            # Reject a changed worker offset, wrong section, changed function
            # storage class, writable code and a substituted external symbol.
            for pos in (table+8, table+12, table+18+16, 59, data.index(b"ReleaseSemaphore")):
                changed = bytearray(data)
                changed[pos] ^= 1
                with self.subTest(arch=arch, offset=pos), self.assertRaises(ValueError):
                    scheduler.check_object("scheduler", arch, bytes(changed))
