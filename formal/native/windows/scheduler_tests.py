"""Check the abstract worker and cancellation model with the pinned Lean kernel."""

from pathlib import Path
import shutil
import tempfile
import unittest

import refine
import scheduler


def proof(row):
    """Build an untrusted witness. Lean reconstructs the bytes from Step."""
    steps = {
        "l": "leave .leave", "e": "enter .enter",
        "L": "own .leave", "E": "own .enter", "R": "own .register",
        "S": "own .submit", "Q": "own .queued",
        "C": "own .cancel", "c": "own .cancel",
        "A": "own .requestCancel" if "S" in row else "own .cancelIO",
        "D": "own .drained" if "A" in row else "own .transferred",
        "F": "own .result" if "D" in row else "own .resolved", "X": "own .close",
    }
    witness = "Record.done"
    for ch in reversed(row):
        witness = f"(Record.{steps[ch]} {witness})"
    return witness


class SchedulerTests(unittest.TestCase):
    def test_histories(self):
        rows = [accepted[0] for _, accepted, _ in scheduler.histories()]

        def wire(lines):
            return ("\n".join(lines) + "\n").encode("ascii")

        self.assertEqual(len(rows), 12)
        scheduler.check_histories(wire(rows))
        for i, (_, accepted, _) in enumerate(scheduler.histories()):
            for row in accepted:
                scheduler.check_histories(wire(rows[:i] + [row] + rows[i+1:]))
                for pos in range(len(row)):
                    with self.subTest(row=row, pos=pos), self.assertRaises(ValueError):
                        scheduler.check_histories(wire(rows[:i] + [row[:pos] + row[pos+1:]] + rows[i+1:]))
        raw = wire(rows)
        for invalid in (raw[:-1], raw + b"\n", raw.replace(b"FX", b"XF"),
                        raw.replace(b"DF", b"FD"), raw.replace(b"c", b"C"),
                        raw.replace(b"ReC", b"Rec"), raw.replace(b"lE", b"El"),
                        raw.replace(b"RQ", b"QR"), raw.replace(b"AD", b"DA")):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                scheduler.check_histories(invalid)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("leanchecker"), "requires the pinned Lean tools")
    def test_scheduler(self):
        lemmas = ("conserves", "worker_bound", "sticky", "disarmed", "waits_for_completion",
                  "after_missed_cancel", "must_drain", "must_close")
        names = [f"Windows.Scheduler.History.{lemma}" for lemma in lemmas]
        names.append("Windows.Scheduler.Record.history")
        source = refine.module_path("Scheduler").read_text(encoding="utf-8")
        source += "\nopen Windows.Scheduler\n"
        rows = {(row, stopped) for _, accepted, stopped in scheduler.histories() for row in accepted}
        self.assertEqual(len(rows), 38)
        for i, (row, stopped) in enumerate(sorted(rows)):
            # The probe emits strict ASCII. Literal characters keep the
            # witnesses independent of Lean's String.toList implementation.
            source += f"theorem trace_{i} : Accepted {list(row)} {str(stopped).lower()} := {proof(row)}\n"
        source += "".join(f"\n#print axioms {name}\n" for name in names)
        source += "".join(f"#print axioms trace_{i}\n" for i in range(len(rows)))
        with tempfile.TemporaryDirectory() as tmp:
            refine.prepare_toolchain(Path(tmp))
            self.assertEqual(refine.compile_module(Path(tmp), "Scheduler", source), [
                f"'{name}' depends on axioms: " + ("[propext, Quot.sound]" if i < 2 else "[propext]")
                for i, name in enumerate(names)
            ] + [f"'trace_{i}' does not depend on any axioms" for i in range(len(rows))])
