"""The standalone kernel reader must reject changes before parsing Lean inputs."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import retail_kernel as kernel
else:
    import retail_kernel as kernel

BUNDLE = os.environ.get("MAKOTO_TEST_RETAIL_KERNEL")


class Bundle(unittest.TestCase):
    def test_unauthenticated_input(self):
        with patch.object(kernel.json, "loads", side_effect=AssertionError("parsed unpinned input")):
            for raw in (b"", b"{}", b"not JSON", b'{"retail":{"../other":"#eval 1"}}'):
                with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, "unrecognized"):
                    kernel.checked(raw)

    def test_reject_before_tool_start(self):
        with TemporaryDirectory() as tmp, patch.object(kernel.subprocess, "check_output",
                                                       side_effect=AssertionError("started Lean")):
            path = Path(tmp)/"input"
            for kind in ("fifo", "symlink", "oversize", "unknown"):
                if kind == "fifo":
                    os.mkfifo(path)
                elif kind == "symlink":
                    path.symlink_to(__file__)
                elif kind == "oversize":
                    with path.open("xb") as file:
                        file.truncate((12 << 20)+1)
                else:
                    path.write_bytes(b"{}")
                args = ["retail_kernel.py", "--lean-bin", tmp, "--bundle", str(path)]
                with self.subTest(kind=kind), patch.object(sys, "argv", args), self.assertRaises(ValueError):
                    kernel.main()
                path.unlink()

    @unittest.skipUnless(BUNDLE, "requires MAKOTO_TEST_RETAIL_KERNEL")
    def test_pinned_sources(self):
        raw = Path(BUNDLE).read_bytes()
        sources = kernel.checked(raw)
        self.assertEqual({k: len(v) for k, v in sources.items()}, kernel.SUITES)
        self.assertEqual(kernel.canonical(sources), raw)
        retail, transient = sources["retail"], sources["transient"]
        for key in ("HeapFirstData", "HeapObserved"):
            self.assertNotEqual(retail[key], transient[key])
            with patch.dict(retail, {key: transient[key]}), self.assertRaises(ValueError):
                kernel.checked(kernel.canonical(sources))
        for suite, key in (("retail", "SailPiece00"), ("retail", "SailPiece32"),
                           ("transient", "HeapTransientData"), ("gmp", "HeapGmpData")):
            files = sources[suite]
            with self.subTest(key=key), patch.dict(files, {key: files[key]+"\n#eval 1\n"}):
                with self.assertRaisesRegex(ValueError, "unrecognized"):
                    kernel.checked(kernel.canonical(sources))


if __name__ == "__main__":
    unittest.main()
