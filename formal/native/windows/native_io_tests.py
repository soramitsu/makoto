"""Check native I/O probe coverage and reject altered observations on any host."""

from contextlib import redirect_stdout
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import native_io


class NativeIOTests(unittest.TestCase):
    def test_read_and_write_responses(self):
        cases = {(name, source, denied): output for name, source, denied, output in native_io.cases()}
        self.assertEqual(len(cases), 17)
        for name, status in (("octet", 77), ("pair", 16)):
            for source in ("empty", "closed"):
                self.assertEqual(cases[name, source, None], (status, b"", b""))
            self.assertEqual(cases[name, "write-only", None], (1, b"", b"read_byte: stdin read failed\n"))
            self.assertEqual(cases[name, "write-only", "stderr"], (1, b"", b""))
        self.assertEqual(cases["pair", "byte-then-closed", None], (249, b"", b""))
        self.assertEqual(cases["workspace", "write-only", "stdout"], (36, b"", b""))
        for name in ("transfer", "search", "divrem", "mask", "codec", "fill", "ledger"):
            self.assertEqual(cases[name, "empty", "stdout"], (0, b"", b""))

    def test_unbound_or_changed_images_and_inexact_traces_fail(self):
        with (tempfile.TemporaryDirectory() as tmp, patch("native_io.kernel32"),
              patch("native_io.pe.parse"), patch("native_io.receipt.bind") as bind,
              patch("native_io.observe") as observe, redirect_stdout(io.StringIO())):
            directory = Path(tmp)
            for name in native_io.refine.FIXTURES:
                (directory / f"{name}.exe").write_bytes(b"synthetic")
                (directory / f"{name}.ofuda").write_bytes(b"synthetic")
                (directory / f"{name}.json").write_bytes(b"{}")
            bind.side_effect = lambda name, *_: ("core", name)
            with self.assertRaisesRegex(ValueError, "mixed"):
                native_io.check("x86_64", directory)
            observe.assert_not_called()

            def change(name, *_):
                if name == "octet":
                    (directory / "octet.exe").write_bytes(b"changed")
                return "core", "build"

            bind.side_effect = change
            with self.assertRaisesRegex(ValueError, "changed executable"):
                native_io.check("x86_64", directory)
            observe.assert_not_called()
            bind.side_effect = None
            bind.return_value = ("core", "build")
            expected = [result for *_, result in native_io.cases()]
            observe.side_effect = expected
            native_io.check("x86_64", directory)
            self.assertEqual(observe.call_count, len(expected))
            for wrong in ((0, b"", b""), (77, b"x", b""), (77, b"", b"x")):
                with self.subTest(wrong=wrong), self.assertRaisesRegex(ValueError, "expected"):
                    observe.side_effect = [wrong]
                    native_io.check("x86_64", directory)


if __name__ == "__main__":
    unittest.main()
