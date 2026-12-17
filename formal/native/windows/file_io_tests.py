"""Check cursor bounds and all native process-termination expectations."""

from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import refine
import scheduler


class FileIOTests(unittest.TestCase):
    def test_publication_checker_rejects_wrong_bytes_and_copies(self):
        for defect in ("changed", "early", "copy", "exit"):
            def child(args, *, cwd, timeout):
                step = int(args[1])
                data = cwd / "d"
                expected = scheduler.expected_files(step)
                if "tmp" in expected:
                    (data / "tmp").write_bytes(expected["tmp"])
                if step == 0 and defect == "early":
                    (data / "live").write_bytes(b"ma")
                if "live" in expected:
                    if defect == "changed":
                        (data / "live").write_bytes(b"makota")
                    elif defect != "copy" and "tmp" in expected:
                        (data / "live").hardlink_to(data / "tmp")
                    else:
                        (data / "live").write_bytes(expected["live"])
                return scheduler.subprocess.CompletedProcess(args, 0 if defect == "exit" else 20000 + step)

            with (self.subTest(defect=defect), tempfile.TemporaryDirectory() as tmp,
                  patch.object(scheduler.subprocess, "run", side_effect=child),
                  self.assertRaisesRegex(ValueError, "publication")):
                scheduler.check_publication("probe", Path(tmp))

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires the pinned Lean tools")
    def test_file_proofs(self):
        code = refine.module_path("FileIO").read_text(encoding="utf-8")
        code += "\nopen Windows.FileIO\n"
        ops = [".write 2", ".write 4", ".syncFile", ".close", ".link",
               ".syncDirectory", ".unlink", ".syncDirectory"]
        cuts = [ops[:n] for n in range(1, 9)] + [ops[:2] + [".failure"], ops[:5] + [".failure"]]
        for step, actions in enumerate(cuts):
            files = scheduler.expected_files(step)
            stage = "none" if "tmp" not in files else f"some {list(files['tmp'])}"
            live = "none" if "live" not in files else f"some {list(files['live'])}"
            committed = str(step in (5, 6, 7)).lower()
            code += f"""
example :
    let s := run {list(b"makoto")} [{", ".join(actions)}]
    (if s.removed then none else some s.written) = {stage} ∧ visible s = {live} ∧
    s.committed = {committed} ∧ s.cleaned = {str(step == 7).lower()} ∧
    s.stopped = {str(step >= 8).lower()} := by decide +kernel
"""
        names = ("offset_roundtrip", "stationary", "sequential", "invariant_all", "publication", "stops")
        deps = ("propext, Quot.sound", "propext, Classical.choice, Quot.sound",
                "propext, Classical.choice, Quot.sound", "propext", "propext", "propext")
        code += "".join(f"#print axioms Windows.FileIO.{name}\n" for name in names)
        with tempfile.TemporaryDirectory() as tmp:
            refine.prepare_toolchain(Path(tmp))
            self.assertEqual(refine.compile_module(Path(tmp), "FileIO", code), [
                f"'Windows.FileIO.{name}' depends on axioms: [{axioms}]"
                for name, axioms in zip(names, deps, strict=True)
            ])
