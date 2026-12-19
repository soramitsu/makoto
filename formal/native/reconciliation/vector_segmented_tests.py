"""Regressions for segmented execution, footprint rules and proof projection."""
from dataclasses import replace
from importlib.util import find_spec
import os
from pathlib import Path
import shutil
from struct import pack
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

AVAILABLE = all(find_spec(n) for n in ("unicorn", "z3", "capstone", "pypcode"))
if AVAILABLE:
    if __package__:
        from . import vector_segmented as audit
    else:
        import vector_segmented as audit
    frame, seg = audit.footprint, audit.seg


@unittest.skipUnless(AVAILABLE, "requires external verification libraries")
class Packets(unittest.TestCase):
    def test_archive_roles(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for key in audit.SIZES:
                (folder/key).write_bytes(key.encode())
            self.assertEqual(audit.read_segment(folder), (b"out", b"pc.bin", b"memory.bin"))
            (folder/"pc.bin").unlink()
            (folder/"pc.bin").symlink_to(folder/"out")
            with self.assertRaisesRegex(ValueError, "pc.bin"):
                audit.read_segment(folder)

    def test_instrument_only_pinned_source(self):
        with self.assertRaisesRegex(ValueError, "Sail runtime"):
            audit.instrument(b"void write_mem(uint64_t address, uint64_t byte)\n{")

    def test_archive_is_never_fresh(self):
        with self.assertRaisesRegex(ValueError, "choose archive"):
            audit.qualify(None, None, Path("snapshot"), None, None, 1, Path("archive"), None)
        with self.assertRaisesRegex(ValueError, "requires"):
            audit.qualify(None, None, None, None, None, 1, None, None)

    def test_reply(self):
        # First and last registers of each bank, including the highest bit.
        x = [1 << 63]+[0]*29+[17, 32, 0xa0000000]
        q = [0xff]+[0]*30+[1 << 127]
        prefix = pack("<36Q", 0x5341494c, 9, 20, *x)+b"".join(n.to_bytes(16, "little") for n in q)
        spans = [(0, b"??"), (8, b"*"), (9, b"abc")]
        data = prefix+b"xy!abc"
        n, out = audit.response(data, spans)
        self.assertEqual((n, out.stack, out.result), (9, b"xy", b"!"))
        expected = dict(zip(audit.sail.SCALAR+audit.sail.Q+["pc"], x+q+[20], strict=True))
        self.assertEqual(out.registers, expected)
        for wrong in (data[:-1], data+b"!", data[:-1]+b"d", bytes(8)+data[8:],
                      data[:8]+bytes(8)+data[16:], data[:280]+b"\x01"+data[281:]):
            with self.assertRaises(ValueError):
                audit.response(wrong, spans)

    def test_projection(self):
        opening = seg.opening()
        snapshot = audit.segment_retail.snapshot
        self.assertTrue(snapshot(opening).startswith("⟨0x100177628, "))
        for key, invalid in (("x31", 0), ("q31", 1 << 128), ("x18", False),
                             ("sp", 1 << 64), ("nzcv", 1), ("pc", -1)):
            with self.assertRaises(ValueError):
                snapshot(replace(opening, registers={**opening.registers, key: invalid}))
        with self.assertRaises(ValueError):
            snapshot(replace(opening, result=opening.result[1:]))
        with self.assertRaises(ValueError):
            snapshot(replace(opening, stack=opening.stack+b"\0"))
        with self.assertRaises(ValueError):
            audit.segment_retail.render({"segments": []}, [opening])

    def test_publishing_order(self):
        ledger = pack("<12Q", *range(12))
        self.assertEqual(seg.publication(ledger), pack("<12Q", 2, 1, 4, 3, 6, 5, 9, 8, 0, 7, 11, 10))
        start = seg.opening()
        end = replace(start, registers={**start.registers, "pc": seg.ce.RETURN},
                      result=seg.publication(ledger))
        seg.post(32, start, end, [ledger]*17)
        with self.assertRaisesRegex(ValueError, "early publication"):
            seg.post(31, start, end, [ledger]*17)
        with self.assertRaisesRegex(ValueError, "wrong final"):
            seg.post(32, start, replace(end, result=ledger), [ledger]*17)


@unittest.skipUnless(AVAILABLE, "requires external verification libraries")
class Access(unittest.TestCase):
    def test_boundaries(self):
        obs = frame.Observer()
        spans = [(seg.STACK, bytes(8)), (seg.ce.RESULT, bytes(96)), (seg.ce.CAPTURE, bytes(8)),
                 (seg.ce.HEADER, bytes(192)), (seg.BASE, bytes(8))]
        stopped = []
        cpu = SimpleNamespace(emu_stop=lambda: stopped.append(True))
        read, write = seg.uc.UC_MEM_READ, seg.uc.UC_MEM_WRITE
        obs.begin(0, spans)
        obs.access(cpu, write, seg.STACK+2, 3, 0, None)
        obs.access(cpu, read, seg.STACK+4, 4, 0, None)
        obs.end()
        counts, masks = obs.records[0]
        self.assertEqual((counts[0], masks[0]), ([4, 3], bytes([0, 0, 2, 2, 3, 1, 1, 1])))
        obs.begin(1, spans+[(p, bytes(8)) for p in seg.ce.BASES])
        for p in seg.ce.BASES:
            obs.access(cpu, read, p, 8, 0, None)
        obs.end()
        self.assertEqual(obs.records[1][1][5:], [b"\x01"*8]*8)
        self.assertFalse(stopped)
        for mode, addr in ((read, seg.STACK+1), (write, seg.ce.CAPTURE), (write, seg.ce.RESULT),
                           (read, seg.BASE), (read, seg.ce.HEADER-1)):
            obs.begin(2, spans)
            obs.access(cpu, mode, addr, 8, 0, None)
            with self.assertRaisesRegex(ValueError, "out-of-frame"):
                obs.end()
        self.assertEqual(len(stopped), 5)

    def test_contract(self):
        stack = bytes(seg.ce.PAGE)
        caller = [stack, bytes(96), b"\1"*8, (bytes(8)+b"\1"*16)*8, bytes(8)]
        counts = [[m.count(1), 0] for m in caller]
        frame.contract(0, (counts, caller), b"")
        for j, offset in ((0, 1087), (0, 1456), (1, 0), (2, 7), (3, 2)):
            wrong = [bytearray(m) for m in caller]
            wrong[j][offset] ^= 1
            with self.assertRaises(ValueError):
                frame.contract(0, (counts, wrong), b"")

    def test_assessments(self):
        # Row zero of the group must be read even when it is maintenance.
        # Row zero of the scalar suffix is maintenance and must be skipped.
        n = 65535
        kinds = bytes(n-254)+b"\1"*254
        masks = [bytes(seg.ce.PAGE), bytes(96), bytes(8), bytes(192), bytes(8)]
        masks.extend(b"\1"*(s*n) for s in seg.ce.STRIDE)
        assessed = bytearray(masks[10])
        assessed[-255*8:-254*8] = bytes(8)
        masks[10] = masks[11] = assessed
        counts = [[m.count(1), 0] for m in masks]
        frame.contract(1, (counts, masks), kinds)
        # Same count, different set of byte addresses.
        assessed[0], assessed[-255*8] = 0, 1
        with self.assertRaisesRegex(ValueError, "assessed_count"):
            frame.contract(1, (counts, masks), kinds)

    def test_translations(self):
        # One aligned load pair, another one eight bytes later, one Q pair.
        code = pack("<3I", 0xa94007e0, 0xa94087e0, 0xad4007e0)
        pc = pack("<3I", 0, 4, 8)
        self.assertEqual(frame.transfers(0, code, pc), (b"\1"*12, [64, 0], 8*(3+1+2+4)))
        for bad in (pc[:-1], pack("<I", 1), pack("<I", 12)):
            with self.assertRaises(ValueError):
                frame.transfers(0, code, bad)

    def test_crossing(self):
        code = pack("<I", 0xfc606800)
        pc = bytes(32*4)
        self.assertEqual(frame.transfers(1, code, pc)[2], 8*(32+32))
        self.assertEqual(frame.transfers(3, code, pc)[2], 8*(32+16+16*8))

    def test_byte_log(self):
        # LDR X0, [SP] plus one fetch and their two table reads.
        code = pack("<I", 0xf94003e0)
        observed = ([[8, 0]]+[[0, 0]]*4, [b"\1"*8, b"\0", b"\0", b"\0", bytes(4)])
        fields = [8]+[0]*7+[4]+[0]*17+[16, 0]
        log = pack("<28Q", *fields)+b"\1"*8+bytes(3)+b"\1"*4

        def check(raw):
            return frame.compare(raw, observed, bytes(4), index=0, image=code)

        self.assertEqual(check(log)["objects"]["stack"]["read_extent"], 8)
        for offset in (0, 8, 80, 208, 216, 224, -1):
            bad = bytearray(log)
            bad[offset] ^= 8 if offset == 208 else 1
            with self.assertRaises(ValueError):
                check(bad)
        for bad in (b"", log[1:], log+b"\x00"):
            with self.assertRaises(ValueError):
                check(bad)


@unittest.skipUnless(shutil.which("clang"), "requires Clang")
class TraceRecorder(unittest.TestCase):
    def test_only_declared_objects(self):
        # Invoke the same byte hooks as the C runtime without building Sail.
        program = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdbool.h>
static const uint64_t table = 0x1000;
static void require_ok(bool ok, const char *msg) {
    if (!ok) { fprintf(stderr, "%s\n", msg); exit(1); }
}
#include "vector_trace.h"
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    uint64_t inputs[][2] = {{0x2000,8},{0x3000,96},{0x4000,8},{0x5000,192},{0x6000,4}};
    trace_begin(inputs, 5, 0);
    trace_instruction(0x6000);
    trace_access(strtoull(argv[1], NULL, 16), argv[2][0]=='w');
    trace_finish();
    return 0;
}
"""
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            src = folder/"trace.c"
            src.write_text(program)
            subprocess.run(["clang", "-std=c11", "-I", str(Path(__file__).resolve().parent),
                            str(src), "-o", "record"], check=True, cwd=folder)
            for addr, mode, error in (
                (0x2007, "w", ""), (0x1020, "r", ""), (0x2008, "r", "outside"),
                (0x1020, "w", "page table"), (0x101f, "r", "page table"),
                (0x3000, "w", "unexpected write"), (0x4000, "w", "unexpected write"),
                (0x6000, "w", "unexpected write")
            ):
                with TemporaryDirectory(dir=folder) as work:
                    run = subprocess.run([folder/"record", hex(addr), mode], cwd=work,
                                         capture_output=True, text=True)
                    self.assertEqual(run.returncode, int(bool(error)), run.stderr)
                    self.assertIn(error, run.stderr)
                    self.assertEqual((Path(work)/"memory.bin").exists(), not error)


@unittest.skipUnless(AVAILABLE and os.environ.get("MAKOTO_SAIL_SEGMENTS"),
                     "set MAKOTO_SAIL_SEGMENTS to the recorded segment directory")
class Recorded(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        evidence = Path(__file__).resolve().parents[3]/"target/services-02"
        cls.trial = audit.propose(evidence)
        cls.packet = audit.read_segment(Path(os.environ["MAKOTO_SAIL_SEGMENTS"])/"31")
        audit.validate(cls.trial, 31, *cls.packet)

    def test_recorded_mutations(self):
        # Change one byte at a time, retaining the real image and all other evidence.
        for index, offsets in enumerate((
            (0, 8, 16, 24, 168, 272, 280, 799, 800, 4896, -1),
            (0, 1000, -1),
            (0, 8, 24, 80, 208, 216, 224, -1)
        )):
            for offset in offsets:
                with self.subTest(file=index, offset=offset):
                    changed = list(self.packet)
                    raw = bytearray(changed[index])
                    raw[offset] ^= 8 if (index, offset) == (2, 208) else 1
                    changed[index] = bytes(raw)
                    with self.assertRaises(ValueError):
                        audit.validate(self.trial, 31, *changed)

    def test_projection_mutations(self):
        plan, states = self.trial.plan, self.trial.states
        prefixes = plan["prefixes"]
        proof = (audit.HERE/"RetailPrefixes.lean").read_bytes()
        audit.segment_retail.check_records(proof, prefixes)
        for offset in (0, 8, 95):
            edited = bytearray.fromhex(prefixes[7])
            edited[offset] ^= 1
            with self.assertRaises(ValueError):
                audit.segment_retail.check_records(proof, [*prefixes[:7], edited.hex(), *prefixes[8:]])
        render = audit.segment_retail.render
        self.assertEqual(audit.digest(render(plan, states)), audit.segment_retail.DATA_DIGEST)
        # Preserve the total step count while moving one boundary.
        steps = [dict(s) for s in plan["segments"]]
        steps[0]["steps"] -= 1
        steps[1]["steps"] += 1
        with self.assertRaisesRegex(ValueError, "projection"):
            render(dict(plan, segments=steps), states)
        for name in ("x18", "q31"):
            regs = dict(states[1].registers)
            regs[name] ^= 1
            with self.assertRaisesRegex(ValueError, "projection"):
                render(plan, [states[0], replace(states[1], registers=regs), *states[2:]])


if __name__ == "__main__":
    unittest.main()
