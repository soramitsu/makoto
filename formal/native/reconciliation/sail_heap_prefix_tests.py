"""Guard dictionary controls and changed-input checks on the 96-step probe."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import sail_heap_prefix as p
else:
    import sail_heap_prefix as p


class Dictionary(unittest.TestCase):
    def test_roundtrip(self):
        # First and last copies, including all allocator operations and
        # even identical initializations, remain at their exact positions.
        events = [(tag,) for tag in (4, 2, 0, 2, 4, 3, 3, 1, 2, 4)]
        anchors, _, nodes, chunks = p.compress(events, [])
        self.assertEqual(anchors, [0, 1, 2, 5, 6, 7, 8, 9])
        self.assertEqual(list(p.expand(events, anchors, nodes, chunks)), events)
        n, lo, hi, a, b = nodes[-1]
        nodes[-1] = (n, lo, hi, b, a)
        self.assertNotEqual(list(p.expand(events, anchors, nodes, chunks)), events)


@unittest.skipUnless(os.environ.get("MAKOTO_TEST_PREFIX_RUN"), "requires an entry probe")
class Entry(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.archive = Path(os.environ["MAKOTO_TEST_PREFIX_RUN"])
        (cls.old, cls.new, cls.cuts, cls.before, cls.after, cls.events, _) = p.parse(cls.archive)
        cls.first = next(i for i, e in enumerate(cls.events) if e[1] == 2**32)
        cls.guard = next(i for i, e in enumerate(cls.events) if e[1] == 2**32 and e[0] == 4)
        cls.next_guard = next(i for i, e in enumerate(cls.events) if e[1] == 2**32+1 and e[0] == 4)

    def test_full(self):
        lives, touched, report = p.replay(self.before, self.after, self.events, self.cuts)
        self.assertEqual((report["events"], report["heap_transient"], report["resizes"]),
                         (442036, 8581, 113))
        _, _, dictionary = p.render(lives, touched, self.events, self.cuts, self.old, self.new)
        self.assertEqual((dictionary["anchors"], dictionary["nodes"], dictionary["repeated"]),
                         (31520, 7997, 410516))

    def test_early_late_or_missing_borrow(self):
        for i, source, reason in (
            (self.guard, self.next_guard, "inactive borrow"),
            (self.next_guard, self.guard, "inactive borrow"),
            (self.first, self.guard, "inactive borrow"),
            (self.guard, self.first, "non-fresh borrow"),
        ):
            changed = self.events.copy()
            changed[i] = self.events[source]
            with self.subTest(i=i, source=source), self.assertRaisesRegex(ValueError, reason):
                p.replay(self.before, self.after, changed, self.cuts)

    def test_out_of_bounds_middle_guard(self):
        # Raw event 3 is an interior copy. The endpoints are still valid.
        changed = self.events.copy()
        changed[3] = changed[3][:6]+(2**31,)+changed[3][7:]
        with self.assertRaisesRegex(ValueError, "magnitude"):
            p.replay(self.before, self.after, changed, self.cuts)

    def test_changed_schedule(self):
        # Both guards are valid and live. Only the exact schedule differs.
        changed = self.events.copy()
        changed[3] = changed[0]
        with self.assertRaisesRegex(ValueError, "different guard or allocation schedule"):
            p.replay(self.before, self.after, changed, self.cuts)
        with self.assertRaisesRegex(ValueError, "different trace length"):
            p.replay(self.before, self.after, self.events[:-1], self.cuts)

    def test_changed_packets_cuts_and_output(self):
        with TemporaryDirectory() as tmp:
            run = Path(tmp)
            (run/"0").mkdir()
            for name in (*p.PINNED, "cuts.bin", "heap-counts.bin"):
                (run/name).write_bytes((self.archive/name).read_bytes())
            for name in ("cuts.bin", "instructions.bin", "0/out", "0/pc.bin", "0/memory.bin"):
                raw = (run/name).read_bytes()
                (run/name).write_bytes(raw[:-1]+bytes([raw[-1] ^ 1]))
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed "+name):
                    p.read_wire(run)
                (run/name).write_bytes(raw)


@unittest.skipUnless(os.environ.get("MAKOTO_TEST_PREFIX_LEAN") and os.environ.get("MAKOTO_TEST_LEAN_BIN"),
                     "requires freshly checked Lean modules")
class Kernel(unittest.TestCase):
    def test_controls(self):
        modules = Path(os.environ["MAKOTO_TEST_PREFIX_LEAN"]).resolve()
        tools = Path(os.environ["MAKOTO_TEST_LEAN_BIN"]).resolve()
        with TemporaryDirectory() as tmp:
            env = dict(os.environ, LEAN_PATH=os.pathsep.join((tmp, str(modules))),
                       PATH=str(tools)+os.pathsep+os.environ["PATH"])
            name = "HeapPrefixControls"
            (Path(tmp)/(name+".lean")).write_bytes((p.heap.HERE/(name+".lean")).read_bytes())
            subprocess.run([tools/"lean", "-s65536", "-j1", "-DwarningAsError=true", "-o",
                            name+".olean", name+".lean"], cwd=tmp, env=env, check=True)
            subprocess.run([tools/"leanchecker", name], cwd=tmp, env=env, check=True)


if __name__ == "__main__":
    unittest.main()
