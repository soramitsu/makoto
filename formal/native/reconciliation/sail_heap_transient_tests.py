"""Refusals for the isolated trace and independent kernel controls."""
from hashlib import sha256
import os
from pathlib import Path
from struct import iter_unpack, pack
import subprocess
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import sail_heap_transient as probe
else:
    import sail_heap_transient as probe


class AllocationTable(unittest.TestCase):
    def test_reject_changed_blocks(self):
        counters = (1410, 2, 16, 14, 3, 0, 0)
        first = (1400, 8, 8, 1)
        second = (1410, 16, 16, 0)
        prefix = pack("<7Q4Q", *counters, *first)
        expected = sha256(pack("<6Q", 1400, 8, 1, 1410, 16, 0)).hexdigest()
        self.assertEqual(probe.table(prefix+pack("<4Q", *second), counters, expected),
                         {1400: (8, 8, 1), 1410: (16, 16, 0)})
        for changed in (first, (1411, 16, 16, 0), (1410, 2**64-8, 16, 0), (1410, 16, 16, 1),
                        (1410, 0, 16, 0), (1410, 16, 0, 0), (1410, 16, 16, 2)):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                probe.table(prefix+pack("<4Q", *changed), counters, expected)
        with self.assertRaises(ValueError):
            probe.table(prefix, counters, expected)


@unittest.skipUnless(os.environ.get("MAKOTO_TEST_TRANSIENT_RUN"), "requires a local transient run")
class TransientTrace(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.archive = Path(os.environ["MAKOTO_TEST_TRANSIENT_RUN"])
        raw = (cls.archive/"heap.bin").read_bytes()
        old, new = [rows for _, rows in probe.cert.records(raw, 2)]
        cls.before = probe.table((cls.archive/"before.bin").read_bytes(), probe.INITIAL, probe.PRE)
        cls.after = probe.table((cls.archive/"after.bin").read_bytes(), probe.FINAL, probe.POST)
        probe.include_registers(cls.before, old)
        probe.include_registers(cls.after, new)
        cls.events = list(iter_unpack("<9Q", (cls.archive/"transient.bin").read_bytes()))

    def test_coverage(self):
        summary = probe.epoch.validate(self.archive)
        data, report = probe.inspect(self.archive, summary["heap_sha256"])
        self.assertIn(b"2810,3890,75501", data)
        self.assertEqual((report["transient"], report["touched"], report["resizes"]), (120, 928, 63))
        self.assertEqual((report["vectors"], report["headers"], report["init"], report["sentinel"]),
                         (185, 2810, 22, 156))

    def test_guards_and_lifetimes(self):
        # Event 154 retires the eight-byte block created at 153. Event
        # 158 is a guard for a different live eight-byte limb array.
        stale = self.events[154]
        future = self.events[53]
        edits = (
            (158, 7, stale[1:3], "stale or mismatched GMP"),
            (0, 7, future[1:3], "stale or mismatched GMP"),
            (158, 8, (self.events[158][8]+8,), "stale or mismatched GMP"),
            (24, 7, (259,), "vector access"),
            (24, 6, (2**63+1,), "vector access"),
            (52, 8, (8,), "sentinel"),
            (0, 6, (2,), "magnitude"),
            (0, 6, (2**32-2,), "magnitude"),
            (0, 6, (2**32,), "magnitude"),
            (0, 5, (2**31,), "magnitude"),
            (0, 4, (1,), "mismatched reservation"),
            (53, 1, (probe.INITIAL[0],), "non-fresh"),
            (53, 2, (2**64-4,), "bad operation"),
            (53, 0, (probe.CLAIM,), "missing resize release"),
            (155, 0, (probe.CREATE,), "missing resize claim"),
            (53, 8, (1,), "unexpected event payload"),
            (1376, 1, stale[1:5], "mismatched reservation"),
            # A different in-range slot does not trip a bounds guard.
            # The address-independent schedule must also match.
            (24, 7, (5,), "different guard"),
        )
        for tick, col, values, error in edits:
            changed = self.events.copy()
            row = changed[tick]
            changed[tick] = row[:col]+values+row[col+len(values):]
            with self.subTest(tick=tick, col=col), self.assertRaisesRegex(ValueError, error):
                probe.replay(self.before, self.after, changed)

    def test_same_endpoint_violations(self):
        # Relocate a short-lived reservation onto another live register.
        # Neither snapshot nor the address-independent digest changes.
        changed = self.events.copy()
        for i in (153, 154):
            row = changed[i]
            changed[i] = row[:2]+(self.before[61940][0],)+row[3:]
        with self.assertRaisesRegex(ValueError, "overlapping live"):
            probe.replay(self.before, self.after, changed)
        with self.assertRaisesRegex(ValueError, "trace length"):
            probe.replay(self.before, self.after, self.events[:-1])
        with self.assertRaisesRegex(ValueError, "allocator result differs"):
            probe.replay(self.before, self.before, self.events)


@unittest.skipUnless(os.environ.get("MAKOTO_TEST_TRANSIENT_LEAN") and os.environ.get("MAKOTO_TEST_LEAN_BIN"),
                     "requires freshly checked Lean modules")
class Kernel(unittest.TestCase):
    def test_controls(self):
        modules = Path(os.environ["MAKOTO_TEST_TRANSIENT_LEAN"]).resolve()
        tools = Path(os.environ["MAKOTO_TEST_LEAN_BIN"]).resolve()
        with TemporaryDirectory() as tmp:
            env = dict(os.environ, LEAN_PATH=os.pathsep.join((tmp, str(modules))),
                       PATH=str(tools)+os.pathsep+os.environ["PATH"])
            name = "HeapTransientControls"
            (Path(tmp)/(name+".lean")).write_bytes((probe.heap.HERE/(name+".lean")).read_bytes())
            subprocess.run([tools/"lean", "-s65536", "-j1", "-DwarningAsError=true", "-o",
                            name+".olean", name+".lean"], cwd=tmp, env=env, check=True)
            subprocess.run([tools/"leanchecker", name], cwd=tmp, env=env, check=True)


if __name__ == "__main__":
    unittest.main()
