"""Native Windows gate controls that can also run on the proof host."""

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch


GATE = runpy.run_path(str(Path(__file__).resolve().parents[3] / "scripts/check-windows-release.py"))


class WindowsReleaseTests(unittest.TestCase):
    def test_native_suite_requires_all_interpreted_cases_without_skips(self):
        status = dict(kind="status", component="Native")
        interpreted = [dict(kind="test", name="a", mode="interpreter", passed=True),
                       dict(kind="example", name="b", mode="interpreter", passed=True),
                       dict(kind="example", name="c", mode="interpreter", passed=True)]
        native = [dict(r, mode="native", skipped=False) for r in interpreted]

        def check(records):
            return GATE["check_suite"]("mask", "\n".join(map(json.dumps, records)))

        self.assertEqual(check([*interpreted, *native, status]), 3)
        for change in (dict(skipped=True), dict(passed=False), dict(name="a"), dict(mode="interpreter")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                check([*interpreted, *native[:2], dict(native[2], **change), status])
        with self.assertRaises(ValueError):
            check([*interpreted[:2], *native[:2], status])
        for name in ("workspace", "octet", "pair"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                GATE["check_suite"](name, json.dumps(status))

    def test_sweep_launches_every_prefix_and_persists_observed_statuses_in_model_order(self):
        seen = []

        def run(command, *, cwd, input, capture_output, timeout):
            self.assertEqual(command, [cwd / "pair.exe"])
            self.assertTrue(capture_output)
            seen.append(input)
            left, right = (input + b"\x07")[:2] if input else (23, 7)
            return subprocess.CompletedProcess(command, (left - right) & 255, b"", b"")

        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.run", run), redirect_stdout(io.StringIO()):
            package = Path(tmp)
            target = package / "pair.status"
            GATE["sweep_pair"](package / "pair.exe", package, target)
            observed = target.read_bytes()
        self.assertEqual(len(observed), 65793)
        self.assertEqual(len(seen), len(set(seen)))
        self.assertEqual(len(seen), 65793)
        self.assertEqual({len(data) for data in seen}, {0, 1, 2})
        self.assertEqual(observed[0x80FF], 129)
        self.assertEqual(observed[65536], 249)
        self.assertEqual(observed[-1], 16)

    def test_native_pair_rejects_wrong_status_and_any_output(self):
        for code, out, err in [(1, b"", b""), (0, b"x", b""), (0, b"", b"x")]:
            result = subprocess.CompletedProcess([], code, out, err)
            with self.subTest(result=result), patch("subprocess.run", return_value=result), self.assertRaises(ValueError):
                GATE["pair_block"](Path("pair.exe"), Path("."), 0)


if __name__ == "__main__":
    unittest.main()
