"""Check the one-shot transport, boot image and recorded control profile."""
from importlib.util import find_spec
import os
from pathlib import Path
from struct import pack, unpack_from
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

AVAILABLE = all(find_spec(n) for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import vector_continuous as audit
    else:
        import vector_continuous as audit

ROOT = Path(__file__).resolve().parents[3]/"target/services-02"


@unittest.skipUnless(AVAILABLE, "requires the external verification environment")
class Continuous(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("MAKOTO_SAIL_RUN"), "requires the full retail run")
    def test_recorded_observations(self):
        # Check the actual archive first. Change only the verifier's private
        # copy so each rejection concerns the specified observation.
        folder = Path(os.environ["MAKOTO_SAIL_RUN"])
        trial = audit.split.propose(ROOT)
        report = audit.verify(trial, folder)
        self.assertEqual(report["checkpoints"], 34)
        self.assertEqual(report["pc_sha256"], audit.vector_hidden.TRACE)
        self.assertEqual(report["controls"]["samples"], 20_069_980)
        read = audit.read
        cases = [("opening.bin", 799, "initial register"),
                 ("opening.bin", -1, "initial register"),
                 ("control.bin", 0, "observation samples"),
                 ("control.bin", 28*8, "observation nRW"),
                 ("control.bin", 88*8, "observation changed have_exception"),
                 ("steps.log", -2, "cumulative checkpoint offsets")]
        for name, offset, reason in cases:
            def change(path, *args):
                data = read(path, *args)
                if path != folder/name:
                    return data
                copy = bytearray(data)
                copy[offset] ^= 1
                return bytes(copy)

            with self.subTest(name=name, offset=offset), patch.object(audit, "read", change):
                with self.assertRaisesRegex(ValueError, reason):
                    audit.verify(trial, folder)

    def test_configuration(self):
        with self.assertRaisesRegex(ValueError, "fresh execution requires"):
            audit.qualify(None, None, None, None, None, None, None, None)
        with self.assertRaisesRegex(ValueError, "choose fresh"):
            audit.qualify(None, None, Path("snapshot"), Path("runtime"), None, Path("archive"), None, None)
        with self.assertRaisesRegex(ValueError, "decoder required"):
            audit.qualify(None, None, None, None, None, Path("archive"), None, None)

    def test_only_opening_state(self):
        seg, ce = audit.seg, audit.seg.ce
        live = [(ce.CAPTURE, b"A"), (ce.HEADER, b"B"), (seg.BASE, b"ABCD")]
        cols = tuple(bytes([0xa0+i])*(i+1) for i in range(8))
        raw, opening = audit.boot_image(live, cols)
        spans = [(seg.STACK, b"\x5a"*4096), (ce.RESULT, b"\xa5"*96), *live,
                 *zip(ce.BASES, cols, strict=True)]
        data = b"".join(d for _, d in spans)
        self.assertEqual(unpack_from("<5Q", raw), (0x100177628, 0x340000000, 20069979, 13, 0))
        self.assertEqual(unpack_from("<3Q", opening), (0x5341494c, 0, 0x100177628))
        regs = [0]*97
        regs[0], regs[8], regs[18] = ce.CAPTURE, ce.RESULT, 0x12345678
        regs[30], regs[31] = ce.RETURN, seg.SP
        self.assertEqual(raw[40:816], pack("<97Q", *regs))
        self.assertEqual(opening[24:800], raw[40:816])
        self.assertEqual(raw[816:1024], b"".join(pack("<QQ", p, len(d)) for p, d in spans))
        self.assertEqual(raw[1024:], data)
        self.assertEqual(opening[800:], data)
        with self.assertRaisesRegex(ValueError, "boot image"):
            audit.boot_image(live[1:], cols)

    def test_control_changes(self):
        baseline = [1,0,0,1,0,0,0,0,1,0,1]+[0]*17+[
            0x501,0x80000000,0,0x33ff,0x300000,255,0x280993519,0x30d00805,
            0x2200132310201127,0,0,128,0x40000000,0,32,0]
        data = pack("<89Q", 20069980, *baseline, *([0]*44))
        self.assertEqual(audit.check_controls(data)["deviations"], 0)
        for word in range(89):
            with self.subTest(word=word):
                bad = bytearray(data)
                bad[8*word] ^= 1
                with self.assertRaisesRegex(ValueError, "wrong control observation"):
                    audit.check_controls(bad)
        for bad in (data[:-1], data+b"\x00"):
            with self.assertRaisesRegex(ValueError, "control file size"):
                audit.check_controls(bad)

    def test_checkpoint_sequence(self):
        parts = [dict(steps=1, stop=0x40+i) for i in range(32)]
        parts.append(dict(steps=20069979-32, stop=0x340000000))
        plan = dict(segments=parts)
        records = [f"{i} {i+1} {64+i:#x}\n".encode() for i in range(32)]
        records.append(b"32 20069979 0x340000000\n")
        raw = b"".join(records)
        audit.check_stops(plan, raw)
        for bad in (raw[:-1], raw+records[-1], b"".join(reversed(records)),
                    raw.replace(b"2 3 0x42", b"2 1 0x42"), raw.replace(b"0x41", b"0x42")):
            with self.assertRaisesRegex(ValueError, "offsets"):
                audit.check_stops(plan, bad)
        parts[2]["steps"] += 1
        parts[3]["steps"] -= 1
        with self.assertRaisesRegex(ValueError, "offsets"):
            audit.check_stops(plan, raw)

    def test_missing_boot(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder/"opening.bin").write_bytes(b"")
            trial = type("Boot", (), {"live": [(1, b"x")]*3, "columns": (b"x",)*8})
            with self.assertRaisesRegex(ValueError, "initial register or memory mismatch"):
                audit.verify(trial, folder)


@unittest.skipUnless(AVAILABLE and os.getenv("MAKOTO_TEST_SAIL_ADAPTER"),
                     "set MAKOTO_TEST_SAIL_ADAPTER to a trusted freshly built model")
class Transport(unittest.TestCase):
    def test_reject_before_execution(self):
        # Only the explicitly selected local adapter is executed. No archived
        # binaries or code bytes are used in these packet checks.
        prog = Path(os.environ["MAKOTO_TEST_SAIL_ADAPTER"]).resolve(strict=True)
        header = pack("<5Q", 0x100177628, 0x340000000, 20069979, 13, 0)
        inputs = pack("<2Q", 0x200000000, 8)
        for data, reason in [
            (b"", "short command"),
            (bytes(40), "wrong retail request"),
            (header+bytes(32*8)+pack("<Q", 1)+bytes(64*8), "bad flags"),
            (header+bytes(97*8+13*16), "invalid span"),
            (header+bytes(97*8)+inputs*13+bytes(8), "overlap")
        ]:
            with TemporaryDirectory() as tmp:
                run = subprocess.run([prog], cwd=tmp, input=data, capture_output=True, timeout=120)
                self.assertEqual(run.returncode, 1)
                self.assertIn(reason, run.stderr.decode())
                self.assertFalse(run.stdout)
                self.assertEqual(list(Path(tmp).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
