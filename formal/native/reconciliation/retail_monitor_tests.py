"""Positive and negative controls for the generated retail evidence."""
from importlib.util import find_spec
import os
from pathlib import Path
from struct import pack, pack_into
import subprocess
from tempfile import TemporaryDirectory
import unittest

AVAILABLE = all(find_spec(n) for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import retail_monitor as monitor
    else:
        import retail_monitor as monitor

# The optional tests use a locally generated proof directory, never an
# archive of external Lean binaries.
PROOFS = os.environ.get("MAKOTO_TEST_RETAIL_LEAN")
LEAN = os.environ.get("MAKOTO_TEST_LEAN_BIN")


@unittest.skipUnless(AVAILABLE, "requires the external verification environment")
class Monitor(unittest.TestCase):
    def setUp(self):
        c = monitor.continuous
        self.packet = pack("<89Q", 20_069_980, *(c.CONTROLS[k] for k in c.FIELDS), *([0]*44))
        self.spans = [(0x30ffff000,4096), (0x330000fa0,96), (0x320000000,8),
                      (0x320002000,192), (0x100174000,537352)]
        for i in range(8):
            n = 1_000_000 if i in (0,7) else 8_000_000
            self.spans.append((0x202000000 + i * 0x1000000 - n, n))
        self.header = bytes(816) + b"".join(pack("<QQ", *a) for a in self.spans)

    def test_adapter_pins(self):
        for name, pin in monitor.ADAPTER.items():
            self.assertEqual(monitor.digest((monitor.HERE/name).read_bytes()), pin)

    def test_counter_projection(self):
        data = monitor.boot_module(self.header, self.packet)
        self.assertIn(b"def samples : Nat := 20069980", data)
        for n in (0, 28, 44, 45, 88):
            bad = bytearray(self.packet)
            bad[8*n] ^= 1
            with self.assertRaisesRegex(ValueError, "control observation"):
                monitor.boot_module(self.header, bad)
        for bad in (self.header[:-1], self.header + b"X"):
            with self.assertRaisesRegex(ValueError, "header size"):
                monitor.boot_module(bad, self.packet)

    @unittest.skipUnless(PROOFS and LEAN, "requires local Lean dependencies")
    def test_lean_observations(self):
        # Make every corrupted module elaborate independently, then require
        # rejection at the intended theorem rather than an import failure.
        src = monitor.boot_module(self.header, self.packet)
        overlapping = bytearray(self.header)
        pack_into("<Q", overlapping, 816+16*12, self.spans[5][0])
        data = monitor.boot_module(overlapping, self.packet)
        cases = [(src, None), (data, "geometry"),
                 (src.replace(b"65, 7,", b"65, 6,", 1), "entries"),
                 (src.replace(b"20069980", b"20069979", 1), "layout")]
        for file, expected in cases:
            with self.subTest(target=expected), TemporaryDirectory() as tmp:
                path = Path(tmp)
                env = dict(os.environ, LEAN_PATH=os.pathsep.join((tmp,PROOFS)))
                (path/"RetailBoot.lean").write_bytes(file)
                (path/"RetailMonitor.lean").write_bytes((monitor.HERE/"RetailMonitor.lean").read_bytes())
                cmd = [Path(LEAN)/"lean", "-j1", "-s65536"]
                subprocess.run([*cmd, "-o", "RetailBoot.olean", "RetailBoot.lean"], cwd=path,
                               env=env, check=True)
                result = subprocess.run([*cmd, "RetailMonitor.lean"], cwd=path, env=env,
                                        text=True, capture_output=True)
                log = result.stdout + result.stderr
                if expected is None:
                    self.assertEqual(result.returncode, 0, log)
                    self.assertNotIn("sorryAx", log)
                else:
                    self.assertEqual(result.returncode, 1, log)
                    self.assertIn("error:", log)
                    self.assertRegex(log, rf"'NiuePay.RetailMonitor\.{expected}' [^\n]*sorryAx")


if __name__ == "__main__":
    unittest.main()
