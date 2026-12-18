"""Check the abstract worker and cancellation model with the pinned Lean kernel."""

from pathlib import Path
import shutil
import tempfile
import unittest

import refine


class SchedulerTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires the pinned Lean tools")
    def test_scheduler(self):
        lemmas = ("conserves", "worker_bound", "sticky", "disarmed", "waits_for_completion", "after_missed_cancel")
        names = [f"Windows.Scheduler.History.{lemma}" for lemma in lemmas]
        source = refine.module_path("Scheduler").read_text(encoding="utf-8")
        source += "".join(f"\n#print axioms {name}\n" for name in names)
        with tempfile.TemporaryDirectory() as tmp:
            refine.prepare_toolchain(Path(tmp))
            self.assertEqual(refine.compile_module(Path(tmp), "Scheduler", source), [
                f"'{name}' depends on axioms: " + ("[propext, Quot.sound]" if i < 2 else "[propext]")
                for i, name in enumerate(names)
            ])
