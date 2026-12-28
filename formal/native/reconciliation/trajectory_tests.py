"""Refusal controls for the archived retail trajectory and its proof generator."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import trajectory as t
else:
    import trajectory as t

BUNDLE = os.environ.get("MAKOTO_TEST_TRAJECTORY")
LEAN = os.environ.get("LEAN_BIN")


class Inputs(unittest.TestCase):
    def test_no_parsing_before_authentication(self):
        with patch.object(t.json, "loads", side_effect=AssertionError("parsed untrusted input")):
            for raw in (b"", b'{"../evil":"#eval 0"}', b'{"RetailTrajectory":"axiom false : False"}'):
                with self.subTest(data=raw), self.assertRaisesRegex(ValueError, "unrecognized"):
                    t.checked(raw)

    def test_no_lean_before_authentication(self):
        with TemporaryDirectory() as tmp, patch.object(t.subprocess, "check_output",
                                                       side_effect=AssertionError("launched Lean")):
            file = Path(tmp)/"data"
            for kind in ("regular", "large", "link", "fifo", "directory"):
                if kind == "large":
                    with file.open("wb") as out:
                        out.truncate(t.MAX_SOURCE+1)
                elif kind == "link":
                    file.symlink_to(__file__)
                elif kind == "fifo":
                    os.mkfifo(file)
                elif kind == "directory":
                    file.mkdir()
                else:
                    file.write_bytes(b"{}")
                args = ["trajectory.py", "--bundle", str(file), "--lean-bin", tmp]
                with self.subTest(kind=kind), patch.object(sys, "argv", args), self.assertRaises(ValueError):
                    t.main()
                file.rmdir() if kind == "directory" else file.unlink()

    def test_full_checkpoint_capture(self):
        empty = {size: bytes(size) for size in (542544, 3819294, 1391294)}
        sizes = [542544, 3819294]*15 + [542544, 1391294, 542544]
        hasher = t.sha256()
        for size in sizes:
            hasher.update(empty[size])

        def read(path, size, _):
            data = empty[size]
            if path == Path("31/out") and edit is not None:
                if edit == "short":
                    return data[:-1]
                return data[:edit] + b"X" + data[edit+1:]
            return data

        with patch.object(t, "read_regular", read), patch.object(t, "CHECKPOINTS", hasher.hexdigest()):
            edit = None
            self.assertEqual(t.checkpoints(Path(".")), [bytes(4976)]*33)
            for edit in ("short", 0, 16, 4992, 1391293):
                with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, "checkpoint"):
                    t.checkpoints(Path("."))

    def test_changed_handlers(self):
        self.assertEqual(tuple(t.handler_sources()), t.HANDLER_MODULES)
        with patch.object(t, "read_regular", return_value=b"def unused := 1"):
            with self.assertRaisesRegex(ValueError, "changed handler sources"):
                t.with_handlers({})
        with self.assertRaisesRegex(ValueError, "overlapping handler sources"):
            t.with_handlers({"SailDirect": ""})
        with self.assertRaisesRegex(ValueError, "changed handler proof reports"):
            t.verify({}, handlers=True)

    def test_changed_inputs(self):
        with patch.object(t, "run_checker", side_effect=AssertionError("unauthenticated input")):
            with self.assertRaisesRegex(ValueError, "wrong boot"):
                t.assemble({}, b"", b"", [])
            raw = bytes(50542768)
            with self.assertRaisesRegex(ValueError, "wrong boot"):
                t.assemble({}, raw, b"", [])
            with patch.object(t, "BOOT", t.digest(raw)), self.assertRaisesRegex(ValueError, "wrong step"):
                t.assemble({}, raw, b"", [])
        with self.assertRaisesRegex(ValueError, "missing trajectory module"):
            t.closure({t.ROOT: "import Unchecked\n"})
        with self.assertRaisesRegex(ValueError, "changed proof"):
            t.verify({t.ROOT: "no axioms"})

    def test_incomplete_module(self):
        for mode in ("blocks", "pages", "joins"):
            with self.subTest(mode=mode), patch.object(t, "run_checker", return_value=b"M\nimport Std\n"):
                with self.assertRaisesRegex(ValueError, "incomplete trajectory module"):
                    list(t.proposals(mode, b""))

    @unittest.skipUnless(LEAN, "requires LEAN_BIN")
    def test_kernel_rejects_changed_specialization(self):
        tool = Path(LEAN).resolve()/"lean"
        with TemporaryDirectory(prefix="wrong-specialization-") as tmp:
            file = Path(tmp)/"Broken.lean"
            text = (t.LOCAL/"TrajectoryRefl.lean").read_text()
            file.write_text(text+"\ntheorem wrong (v : Nat) : v + 1 = v := by kernel_refl\n")
            cmd = [tool, "-j1", file.name]
            result = subprocess.run(cmd, capture_output=True, text=True, cwd=tmp,
                                    env=dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1"))
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("(kernel) declaration type mismatch", result.stdout+result.stderr)

    @unittest.skipUnless(BUNDLE, "requires MAKOTO_TEST_TRAJECTORY")
    def test_closed_pinned_source(self):
        raw = Path(BUNDLE).read_bytes()
        files = t.checked(raw)
        self.assertEqual(t.closure(files), files)
        self.assertEqual(len(t.with_handlers(files)), 766)
        self.assertEqual(t.canonical(files), raw)
        for path in t.LOCAL.glob("Trajectory*.lean"):
            self.assertEqual(files[path.stem], path.read_text(), path.name)
        self.assertEqual(sum(name.startswith("Call") and "Page" in name for name in files), 489)
        self.assertIn("theorem agreement", files["RetailTrajectory"])
        self.assertIn("theorem everyStep", files[t.ROOT])
        for marker in (b"theorem agreement", b"def imageCode", b"theorem checkedLeaf",
                       b"def start : Frame", b"def data0 : Window", b"def store (bytes",
                       b"theorem everyStep"):
            offset = raw.index(marker)
            with self.subTest(marker=marker), self.assertRaisesRegex(ValueError, "unrecognized"):
                t.checked(raw[:offset]+b"X"+raw[offset+1:])


if __name__ == "__main__":
    unittest.main()
