"""Check moved Rust code, source locations and panic targets in the measured pair."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import vector_control as vc
else:
    import vector_control as vc

ROOT = Path(__file__).resolve().parents[3] / "target/services-02"


class ControlTests(unittest.TestCase):
    def test_page_and_call_follow_pc(self):
        # ADRP X9,+0 then ADD X9,X9,#32. Equal bytes across a page
        # boundary have different meanings. BL at 0xffc jumps back four.
        words = [0x90000009, 0x91008129, 0x97ffffff]
        self.assertEqual(vc._pointer(0xff4, words, 0, 9), 32)
        self.assertEqual(vc._pointer(0x1004, words, 0, 9), 4128)
        vc._call(0xff4, words, 2, 0xff8)
        with self.assertRaisesRegex(ValueError, "call destination"):
            vc._call(0x1004, words, 2, 0xff8)
        with self.assertRaisesRegex(ValueError, "pointer calculation"):
            vc._pointer(0x1004, words, 0, 8)

    def linked(self, kind):
        before = ROOT / "niuepay-collected" / kind / "measure"
        after = ROOT / "niuepay-vector" / kind / "measure"
        if not (before.exists() and after.exists()):
            self.skipTest(f"requires the {kind} timing archives")
        result = vc.audit(before, after, kind)
        self.assertEqual(len(result["calls"]), 8)
        self.assertEqual(len(result["changed"]), 8 if kind == "chain" else 16)
        self.assertEqual(len(result["failure_changed"]), 6)
        image = vc.arm.Image(after)
        parts = vc._inspect(image)
        base, fail = parts["start"], parts["fail"]
        loc = vc._pointer(base, parts["words"], 1045, 9)
        source = parts["strings"] + parts["locations"][0][1]
        message = parts["strings"] + parts["messages"][0] + 1
        corruptions = (
            ("unexpected Rust loop difference", base+4*200, 0),
            ("different Rust call destination", base+4*1051, 0),
            ("Rust location outside constants", base+4*1045, 21),
            ("different pointer calculation", base+4*1045, 0),
            ("different Rust location metadata", loc+16, 0),
            ("wrong Rust location file", source, 0),
            ("different Rust number formatter", parts["formatter"][0][0], 0),
            ("different Rust panic text", message, 0),
            ("unexpected slice failure instructions", fail+4*2, 0),
            ("different Rust call destination", fail+4*16, 0),
            ("code slot 0", vc.integrity.BASE+3000, 0),
        )
        with TemporaryDirectory() as tmp:
            modified = Path(tmp) / "measure"
            for reason, addr, shift in corruptions:
                with self.subTest(kind=kind, address=addr, shift=shift):
                    data = bytearray(image.data)
                    data[addr-vc.integrity.BASE+shift//8] ^= 1 << (shift % 8)
                    modified.write_bytes(data)
                    with self.assertRaisesRegex(ValueError, reason):
                        vc.audit(before, modified, kind)

    def test_chain(self):
        self.linked("chain")

    def test_slices(self):
        self.linked("slices")


if __name__ == "__main__":
    unittest.main()
