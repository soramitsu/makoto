"""Regressions for the independent grouped success schedule."""
from pathlib import Path
import struct
import unittest

if __package__:
    from . import vector_schedule as s
else:
    import vector_schedule as s

ROOT = Path(__file__).resolve().parents[3]/"target/services-02"
CHAIN = ROOT/"niuepay-vector/chain/measure"
REBUILD = ROOT/"niuepay-vector-rebuild/chain/measure"


class Layout(unittest.TestCase):
    def test_local_offsets(self):
        self.assertEqual(s.pcs(0x1234, 1, 3), bytes.fromhex("381200003c120000"))
        self.assertEqual(s.relative(0x2000, 0x1ffc, 19), (1 << 19)-1)
        for x in (0x2002, 0x2000+(1 << 20), 0x2000-(1 << 20)-4):
            with self.assertRaisesRegex(ValueError, "branch range"):
                s.relative(0x2000, x, 19)

    def test_loop_counts(self):
        for groups, suffix in ((1, b"\x00"), (2, b"\x01\x00"), (255, b"\x01"*255)):
            pc = s.batch_trace(256*groups+len(suffix), suffix)
            offsets = [i for i, in struct.iter_unpack("<I", pc)]
            self.assertEqual(offsets[0], s.BATCH)
            self.assertEqual(offsets[-1], s.BATCH+4*62)
            self.assertEqual(offsets.count(s.BATCH+4*83), groups)
            self.assertEqual(offsets.count(s.BATCH+4*114), groups*32)
            self.assertEqual(offsets.count(s.SCALAR+4*1012), len(suffix))
            self.assertEqual(offsets.count(s.SCALAR+4*1038), sum(suffix))
            self.assertEqual(offsets.count(s.SCALAR+4*1025), len(suffix)-sum(suffix))

    def test_order_sensitivity(self):
        a = s.batch_trace(258, b"\x00\x01")
        b = s.batch_trace(258, b"\x01\x00")
        self.assertEqual(len(a), len(b))
        self.assertNotEqual(s.sha256(a).digest(), s.sha256(b).digest())

    def test_bad_suffix(self):
        for n, tail in ((256, b""), (5, bytes(5)), (257, b"\x02"),
                        (257, b"\x00\x00"), (65537, b"\x00")):
            with self.assertRaises(ValueError):
                s.batch_trace(n, tail)

    def test_input_identity(self):
        with self.assertRaisesRegex(ValueError, "different retail"):
            s.prefixes([b"x"]*8, [(0, 1)])
        with self.assertRaisesRegex(ValueError, "truncated"):
            s.audit(bytes(70))


@unittest.skipUnless(CHAIN.is_file(), "requires retained chain")
class Linked(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = s.read_regular(CHAIN, 1 << 20, "invalid retained image")

    def test_checked_regions(self):
        calls, controls = s.branches(self.data)
        self.assertEqual((len(calls), controls), (16, 116))
        if REBUILD.is_file():
            other = s.read_regular(REBUILD, 1 << 20, "invalid rebuild")
            self.assertEqual(s.sha256(other).hexdigest(), s.IMAGES[1])
            self.assertEqual(s.branches(other), (calls, controls))

    def test_changed_edges_below_digest_check(self):
        for base, site, bit in ((s.THUNK, 6, 0), (s.CLOSURE, 25, 0), (s.ADAPTER, 71, 0),
                                (s.BATCH, 269, 5), (s.BATCH, 367, 5), (s.BATCH, 411, 0),
                                (s.SCALAR, 955, 0), (s.SCALAR, 1024, 0), (s.SCALAR, 1522, 5)):
            data = bytearray(self.data)
            data[base+site*4] ^= 1 << bit
            with self.assertRaisesRegex(ValueError, "control word"):
                s.branches(data)

    def test_added_branch(self):
        data = bytearray(self.data)
        struct.pack_into("<I", data, s.BATCH+114*4, 0x14000000)
        with self.assertRaisesRegex(ValueError, "control word"):
            s.branches(data)
        with self.assertRaisesRegex(ValueError, "different measured"):
            s.audit(bytes(data))

    def test_whole_seed(self):
        report = s.audit(self.data)
        phases = report["segments"]
        self.assertEqual(len(phases), 33)
        self.assertEqual(len(report["prefixes"]), 17)
        self.assertEqual(phases[0]["start"], s.BASE+s.THUNK)
        self.assertEqual(phases[-1]["stop"], s.RETURN)
        self.assertEqual(sum(p["steps"] for p in phases[::2]), 1472)
        self.assertEqual(sum(p["groups"] for p in phases[1::2]), 3891)
        self.assertEqual(sum(p["suffix"] for p in phases[1::2]), 3904)
        self.assertEqual(report["steps"], 20_069_979)
        self.assertEqual(report["sha256"], "e45c62c5aa623a6dc734502082919ff19d0f523e3aa8950922a346ef53d03288")


if __name__ == "__main__":
    unittest.main()
