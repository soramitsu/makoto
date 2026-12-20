"""Adversarial checks for the Sail heap snapshot decoder and Lean checker."""
from hashlib import sha256
import os
from pathlib import Path
from struct import pack
import subprocess
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import heap_certificate as cert
else:
    import heap_certificate as cert


ROOTS = [(i, 0, 0, i+1, (i+1)*16, 16, 8, (i+1)*16, 16) for i in range(cert.ROOTS)]
VECTOR = (3, 1, 4, 4101, 32768, 64, 8, 32768, 64)
HEADER = (3, 2, 1392, 4100, 32752, 16, 8, 32752, 16)
LIMBS = (3, 3, 1393, 4102, 32832, 8, 8, 32832, 8)
GROWN = (3, 3, 1393, 4402, 32832, 16, 8, 32832, 16)
BASE = ROOTS+[VECTOR, HEADER]


def snapshot(tick, rows):
    return pack("<QQ", tick, len(rows))+b"".join(pack("<9Q", *row) for row in rows)


def sample(*states):
    return b"".join(snapshot(i, rows) for i, rows in enumerate(states))+pack("<QQ", 33, 0)


def change(row, index, value):
    return row[:index]+(value,)+row[index+1:]


class HeapCertificate(unittest.TestCase):
    def test_timeline(self):
        raw = sample(BASE+[LIMBS], BASE+[GROWN], BASE)
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"heap.bin"
            path.write_bytes(raw)
            with self.assertRaisesRegex(ValueError, "footer"):
                cert.proof_inputs(path)  # A prefix is not a qualifying full run.
            modules, prints, report = cert.proof_inputs(path, samples=33)
        self.assertEqual(list(modules), list(prints))
        self.assertEqual(report["heap_sha256"], sha256(raw).hexdigest())
        self.assertEqual(report["data_sha256"], sha256(modules["HeapObserved"]).hexdigest())
        self.assertEqual([r["rows"] for r in report["snapshots"]], [1394, 1394, 1393])
        self.assertEqual([r["high"] for r in report["snapshots"]], [4102, 4402, 4402])
        self.assertEqual((report["new_ids"], report["retired_ids"]), (1, 2))
        self.assertEqual(modules["HeapObserved"].count(b"by decide +kernel"), 5)
        self.assertEqual(report["in_place_resize"], dict(before=0, after=1, old_index=1393,
                         index=1393, owner=3, old_id=4102, new_id=4402, old_size=8, size=16))
        self.assertIn("inPlace", prints["HeapObserved"][1].split())
        self.assertEqual(modules["HeapObserved"].count(b"theorem inPlace"), 1)

    def test_no_resize_witness(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"heap.bin"
            path.write_bytes(sample(BASE))
            modules, prints, report = cert.proof_inputs(path, samples=33)
        self.assertIsNone(report["in_place_resize"])
        self.assertNotIn("inPlace", prints["HeapObserved"][1].split())
        self.assertNotIn(b"theorem inPlace", modules["HeapObserved"])

    def test_order_and_predecessors(self):
        prior = {r[3]: (i, r) for i, r in enumerate(BASE+[LIMBS])}
        words = cert.witnesses(BASE+[GROWN], prior)
        self.assertEqual(len(words), len(BASE)+1)
        for i, r in enumerate(BASE+[GROWN]):
            w = words[i]
            self.assertEqual(w % (1 << 576), int.from_bytes(pack("<9Q", *r), "little"))
            for slot in (0, 2):
                rank = (w >> (576+16*slot)) % 65536
                self.assertEqual((words[rank] >> (592+16*slot)) % 65536, i)
            self.assertEqual(w >> 640, i if r != GROWN else 0)

    def test_clock_and_framing(self):
        first = snapshot(0, BASE)
        end = pack("<QQ", 33, 0)
        malformed = (b"", first, end, first+end[:-1], first+end+b"!",
                     first+first+end, snapshot(1, BASE)+end, first+snapshot(33, BASE)+end,
                     first+pack("<QQ", 34, 0), pack("<QQ", 0, 2**64-1),
                     snapshot(0, ROOTS[:-1])+end)
        for raw in malformed:
            with self.subTest(size=len(raw)), self.assertRaises(ValueError):
                cert.render(raw, 33)
        for n in (None, False, 1, cert.SAMPLES+1, "33", 33.0):
            with self.subTest(count=n), self.assertRaises(ValueError):
                cert.render(first+end, n)

    def test_first_binding(self):
        def allocation(i, owner, kind, parent, birth, width):
            addr = 65536+i*32
            return (owner, kind, parent, birth, addr, width, 8, addr, width)

        old = ROOTS+[allocation(i, 0, 1, 1, i+1, 16) for i in range(1391, 1887)]
        old[1431] = allocation(1431, 853, 2, 854, 61910, 16)
        old[1877] = allocation(1877, 1319, 3, 1320, 61940, 8)
        new = old[:1432]+[allocation(2000, 853, 3, 1432, 76246, 8)]+old[1432:]
        new[1878] = allocation(1877, 1319, 3, 1320, 76253, 16)
        raw = snapshot(0, old)+snapshot(1, new)+pack("<QQ", 2, 0)
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"heap.bin"
            path.write_bytes(raw)
            opening = Path(tmp)/"opening.bin"
            boot = pack("<3Q", 0x5341494c, 0, 0x100177628)+bytes(248)+pack("<Q", 0x30ffff5b0)
            opening.write_bytes(boot)
            instructions = Path(tmp)/"instructions.bin"
            packet = bytes.fromhex("2c76170001000000ff8300d10c0000012726252423222120"
                                   "030201001f90f5ff0f03000000")
            instructions.write_bytes(packet)
            sources, prints, report = cert.proof_inputs(path, samples=2, first=True)
            self.assertEqual(list(sources), list(prints))
            self.assertEqual(report["first"]["address"], old[1877][4])
            self.assertEqual(report["first"]["packet_sha256"], sha256(packet).hexdigest())
            self.assertIn(hex(old[1877][4]).encode(), sources["HeapFirstData"])
            forged = Path(tmp)/"epoch.bin"
            forged.write_bytes(bytes(76*64))
            with self.assertRaisesRegex(ValueError, "allocator observations"):
                cert.proof_inputs(path, samples=2, epoch=True)
            for i in (0, 8, 13, 16, 28, 29):
                instructions.write_bytes(packet[:i]+bytes([packet[i]^1])+packet[i+1:])
                with self.subTest(changed=i), self.assertRaisesRegex(ValueError, "unexpected first step"):
                    cert.first_data(path, raw, report)
            instructions.write_bytes(packet)
            opening.write_bytes(boot[:-1])
            with self.assertRaisesRegex(ValueError, "observation"):
                cert.first_data(path, raw, report)
            opening.write_bytes(boot[:-1]+b"!")
            with self.assertRaisesRegex(ValueError, "unexpected first boot"):
                cert.first_data(path, raw, report)

    @unittest.skipUnless(os.environ.get("MAKOTO_TEST_EPOCH_RUN"), "requires isolated observer output")
    def test_epoch(self):
        path = Path(os.environ["MAKOTO_TEST_EPOCH_RUN"])/"heap.bin"
        sources, prints, report = cert.proof_inputs(path, samples=2, epoch=True)
        self.assertEqual(list(sources), list(prints))
        self.assertEqual(report["epoch_sha256"], sha256((path.parent/"epoch.bin").read_bytes()).hexdigest())
        self.assertEqual(sum(len(t.split()) for _, t in prints.values()), 93)

    def test_no_indirect_inputs(self):
        with TemporaryDirectory() as tmp:
            heap = Path(tmp)/"heap"
            heap.write_bytes(sample(BASE))
            link = Path(tmp)/"other"
            link.symlink_to(heap)
            with self.assertRaises(ValueError):
                cert.proof_inputs(link, samples=33)

    def test_layout(self):
        for bad in (change(LIMBS, 0, 4), change(LIMBS, 1, 2), change(LIMBS, 2, 0),
                    change(LIMBS, 2, 1394), change(LIMBS, 3, 1), change(LIMBS, 3, VECTOR[3]),
                    change(LIMBS, 6, 4), change(LIMBS, 8, 9),
                    LIMBS[:4]+(0, 8, 8, 0, 8),
                    LIMBS[:4]+(2**64-8, 8, 8, 2**64-8, 8),
                    LIMBS[:4]+(32831, 8, 8, 32831, 8),
                    LIMBS[:4]+(32824, 8, 8, 32824, 8),
                    LIMBS[:4]+(32832, 9, 8, 32832, 9)):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                cert.render(sample(BASE+[bad]), 33)
        for bad in (BASE[1:]+BASE[:1], ROOTS+[HEADER, VECTOR], ROOTS+[change(VECTOR, 2, 6)]):
            with self.assertRaises(ValueError):
                cert.render(sample(bad), 33)

    def test_lifetime(self):
        before = BASE+[LIMBS]
        for bad in (BASE+[change(GROWN, 3, LIMBS[3])], BASE+[change(GROWN, 3, 4000)],
                    BASE+[LIMBS[:4]+(65536, 8, 8, 65536, 8)],
                    ROOTS+[change(change(VECTOR, 0, 2), 2, 3)]):
            with self.subTest(row=bad[-1]), self.assertRaises(ValueError):
                cert.render(sample(before, bad), 33)
        with self.assertRaisesRegex(ValueError, "retired"):
            cert.render(sample(before, BASE, before), 33)

    @unittest.skipUnless(os.environ.get("MAKOTO_TEST_HEAP_LEAN") and
                         os.environ.get("MAKOTO_TEST_LEAN_BIN"), "requires local Lean modules")
    def test_kernel(self):
        """Bypass the Python rejection path. Recheck good and bad rows directly."""
        prior = {r[3]: (i, r) for i, r in enumerate(BASE+[LIMBS])}
        old = cert.witnesses(BASE+[LIMBS], {})
        new = cert.witnesses(BASE+[GROWN], prior)
        # Keep the last rows small and make every unrelated position invalid.
        # Each check examines a single row and its immediately relevant witnesses.
        cases = [("old", old[-1]), ("fresh", new[-1]),
                 ("wrap", new[-1]+(2**64-8-LIMBS[4])*((1 << 256)+(1 << 448))),
                 ("overlap", old[-1]-(8 << 256)-(8 << 448)),
                 ("root", old[-1]+1), ("rank", old[-1] ^ (1 << 576)),
                 ("parent", old[-1]+(1 << 128)),
                 ("resize", new[-1]+((LIMBS[3]-GROWN[3]) << 192)+(1393 << 640)),
                 ("wrongPrior", old[-1]+(1392 << 640))]
        lines = ["import HeapEpoch", "open NiuePay.HeapLayout NiuePay.HeapEpoch"]
        for name, word in cases:
            lines.append(f"def {name} : Table := ⟨1394, 4402, fun i => "
                         f"if i = 1393 then {hex(word)} else "
                         f"if i = 1392 then {hex(old[-2])} else "
                         f"if i = 1391 then {hex(old[-3])} else 0⟩")
        lines += [
            "example : checked old 1393 = true := by decide +kernel",
            "example : checked fresh 1393 = true := by decide +kernel",
            "example : existing {old with high := 4102} fresh 1393 = true := by decide +kernel",
            "example : existing old resize 1393 = false := by decide +kernel",
            "example : existing old wrongPrior 1393 = false := by decide +kernel",
            "example : existing old {old with raw := fun i => old.raw i + (1393 <<< 640)} "
            "1393 = true := by decide +kernel",
            "example : sorted old false 1392 = true := by decide +kernel",
            "example : sorted overlap false 1392 = false := by decide +kernel",
        ]
        for name in ("wrap", "root", "rank", "parent"):
            lines.append(f"example : checked {name} 1393 = false := by decide +kernel")
        with TemporaryDirectory() as tmp:
            (Path(tmp)/"Probe.lean").write_text("\n".join(lines)+"\n")
            env = dict(os.environ, LEAN_PATH=os.environ["MAKOTO_TEST_HEAP_LEAN"])
            lean = Path(env["MAKOTO_TEST_LEAN_BIN"])/"lean"
            proc = subprocess.run([lean, "-j1", "-DwarningAsError=true", "Probe.lean"],
                                  cwd=tmp, text=True, env=env, capture_output=True)
            self.assertEqual(proc.returncode, 0, proc.stdout+proc.stderr)


if __name__ == "__main__":
    unittest.main()
