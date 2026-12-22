"""Bounded evidence ingestion and corruption controls for step_replay."""
from importlib.util import find_spec
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

AVAILABLE = all(find_spec(n) for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import sail_entry, step_capture, step_replay as replay
    else:
        import sail_entry
        import step_capture
        import step_replay as replay

ROOT = Path(__file__).resolve().parents[3]/"target/services-02"
TRUSTED = os.environ.get("MAKOTO_TEST_STEP_RUNNER")
RUN = os.environ.get("MAKOTO_TEST_STEP_RUN")


@unittest.skipUnless(AVAILABLE, "requires the vector audit environment")
class Packets(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.run = self.tmp/"archive"
        self.run.mkdir()

    def populate(self):
        for name in replay.LIMITS:
            (self.run/name).write_bytes(b"a")
        for j in range(33):
            part = self.run/str(j)
            part.mkdir()
            for name in replay.split.SIZES:
                (part/name).write_bytes(bytes([j]))

    def test_snapshot_private(self):
        self.populate()
        out = self.tmp/"copy"
        files = replay.freeze(self.run, out)
        self.assertEqual(len(files), 105)
        (self.run/"instructions.bin").write_bytes(b"replacement")
        self.assertEqual((out/"instructions.bin").read_bytes(), b"a")
        self.assertEqual(files["32/out"]["sha256"], replay.digest(bytes([32])))
        with self.assertRaises(FileExistsError):
            replay.freeze(self.run, out)

    def test_unknown_or_missing(self):
        self.populate()
        extra = self.run/"8/extra"
        extra.touch()
        with self.assertRaises(ValueError):
            replay.freeze(self.run, self.tmp/"unknown")
        extra.unlink()
        (self.run/"heap-counts.bin").unlink()
        with self.assertRaises(ValueError):
            replay.freeze(self.run, self.tmp/"missing")

    def test_directory_links(self):
        self.populate()
        link = self.tmp/"root"
        link.symlink_to(self.run)
        with self.assertRaises(OSError):
            replay.freeze(link, self.tmp/"bad-root")
        part = self.run/"2"
        part.rename(self.tmp/"moved")
        part.symlink_to(self.tmp/"moved")
        with self.assertRaises(OSError):
            replay.freeze(self.run, self.tmp/"bad-part")

    def test_stream_bounds(self):
        self.populate()
        target = self.run/"instructions.bin"
        target.unlink()
        for kind in ("fifo", "link", "empty", "large"):
            with self.subTest(kind=kind):
                if kind == "fifo":
                    os.mkfifo(target)
                elif kind == "link":
                    target.symlink_to(self.run/"control.bin")
                else:
                    with target.open("xb") as f:
                        if kind == "large":
                            f.truncate(replay.LIMITS[target.name]+1)
                with self.assertRaisesRegex(ValueError, "invalid instructions"):
                    replay.freeze(self.run, self.tmp/kind)
                target.unlink()

    def test_replacement_after_stat(self):
        path = self.run/"control.bin"
        path.write_bytes(b"a")
        new = self.tmp/"new"
        new.write_bytes(b"b")
        real_open = os.open

        def swap(*args, **kw):
            os.replace(new, path)
            return real_open(*args, **kw)

        with replay.directory(self.run) as fd, patch.object(os, "open", swap):
            with self.assertRaisesRegex(ValueError, "changed control"):
                replay.copy_record(fd, path.name, 712, self.tmp/"out")

    def test_instrumentation(self):
        for name in step_capture.retail_monitor.ADAPTER:
            (self.run/name).write_bytes((step_capture.HERE/name).read_bytes())
        source = self.run/"vector_continuous.h"
        source.write_bytes(source.read_bytes()+b" ")
        with self.assertRaisesRegex(ValueError, "changed observer"):
            step_capture.instrument(self.run)
        for changed in ("", "hook hook"):
            with self.assertRaisesRegex(ValueError, "unexpected observer"):
                step_capture.replace(changed, "hook", "never")

    def test_no_mode_fallback(self):
        for files in ({}, {"runtime": self.tmp}, {"archive": self.run, "gmp": self.tmp}):
            with self.assertRaisesRegex(ValueError, "either"):
                replay.qualify(None, None, None, 1, None, None, **files)

    def test_short_history(self):
        self.populate()
        with self.assertRaisesRegex(ValueError, "boundary"):
            replay.history(self.run)
        with self.assertRaisesRegex(ValueError, "prefix"):
            replay.corruptions(bytes(25))

    @unittest.skipUnless(RUN, "requires the retail recording")
    def test_entry_records(self):
        with (Path(RUN)/"instructions.bin").open("rb") as stream:
            original = stream.read(sail_entry.SIZE)
        records = sail_entry.buffers(original)
        self.assertEqual(len(records), 96)
        self.assertEqual(b"".join(v.to_bytes(n, "little") for n, v in records), original)
        for invalid in (original[:-1], original+b"\0"):
            with self.assertRaisesRegex(ValueError, "length"):
                sail_entry.buffers(invalid)
        for index, value in ((12, 11), (13, 33), (14, 2), (15, 98)):
            damaged = bytearray(original)
            damaged[index] = value
            with self.assertRaisesRegex(ValueError, "bounds"):
                sail_entry.buffers(damaged)

    def test_caller_framing(self):
        self.populate()
        first = self.run/"0/pc.bin"
        with self.assertRaisesRegex(ValueError, "PC extent"):
            list(sail_entry.slices(self.run))
        first.write_bytes(bytes(4))
        with self.assertRaisesRegex(ValueError, "truncated packet"):
            list(sail_entry.slices(self.run))
        (self.run/"instructions.bin").write_bytes(bytes([255])*16)
        with self.assertRaisesRegex(ValueError, "past end"):
            list(sail_entry.slices(self.run))
        first.write_bytes(bytes(4*97))
        (self.run/"instructions.bin").write_bytes(bytes(16*97))
        with self.assertRaisesRegex(ValueError, "oversized caller piece"):
            list(sail_entry.slices(self.run))

    @unittest.skipUnless(RUN, "requires the retail recording")
    def test_caller_positions(self):
        segments = list(sail_entry.slices(Path(RUN)))
        self.assertEqual([j for j, _, _ in segments], list(range(0, 33, 2)))
        self.assertEqual((segments[0][1], segments[-1][1]), (0, 20069945))
        self.assertEqual(sum(len(b) for _, _, b in segments), 107714)
        with (Path(RUN)/"instructions.bin").open("rb") as stream:
            stream.seek(-len(segments[-1][2]), os.SEEK_END)
            self.assertEqual(segments[-1][2], stream.read())

    @unittest.skipUnless(TRUSTED and RUN, "supply a locally built runner and a step archive")
    def test_executable(self):
        # Only the test harness selects the trusted local program. Neither
        # qualification mode takes an executable path from the evidence.
        packet = replay.history(Path(RUN))
        boot, _ = replay.continuous.boot_image(*replay.continuous.seg.fixtures(
            (ROOT/"niuepay-vector/chain/measure").read_bytes())[:2])
        self.assertEqual(replay.digest(boot), replay.BOOT)
        (self.tmp/"boot").write_bytes(boot)
        (self.tmp/"schedule").write_bytes(packet)
        controls = replay.mutations(Path(TRUSTED), Path(RUN), self.tmp)
        self.assertEqual(len(controls), 20)


if __name__ == "__main__":
    unittest.main()
