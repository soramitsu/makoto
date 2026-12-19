"""Public entry checks using just the two linked instruction ranges."""
from importlib.util import find_spec
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

OPTIONAL = all(find_spec(name) is not None for name in ("capstone", "z3"))
if OPTIONAL:
    if __package__:
        from . import vector_entry as ve
    else:
        import vector_entry as ve

# Both builds have the same entry and tail. Fill omitted words 72..411
# with zeroes. The full-image check has separate pins for the two links.
BODY = bytes.fromhex("""
ff0307d1 ef3b126d ed33136d eb2b146d e923156d fc6f16a9
fa6717a9 f85f18a9 f65719a9 f44f1aa9 fd7b1ba9 fdc30691
f30300aa 200440f9 08fc50d3 480400b5 480440f9 1f0100eb
e1030054 680440f9 1f0100eb 81030054 880440f9 1f0100eb
21030054 a80440f9 1f0100eb c1020054 c80440f9 1f0100eb
61020054 e80440f9 1f0100eb 01020054 b00b40f9 080640f9
1f0100eb 81010054 600641ad e08706ad 600642ad e08707ad
600640ad e08705ad fc5b40f9 1f0004f1 22020054 160080d2
4d010014 000080d2 e1008052 fd7b5ba9 f44f5aa9 f65759a9
f85f58a9 fa6757a9 fc6f56a9 e923556d eb2b546d ed33536d
ef3b526d ff030791 c0035fd6 f02300f9 180080d2 160080d2
ebdf4ba9 e9a34ca9 e8a708a9 e9a34da9 e8a707a9 e9ab4fa9
""") + bytes(340*4) + bytes.fromhex("""
0000168b 02000014 010080d2 e08746ad 600601ad
e08747ad 600602ad e08745ad 600600ad 8efeff17
""")


@unittest.skipUnless(OPTIONAL, "requires Capstone and Z3")
class EntryTests(unittest.TestCase):
    def test_both_links_and_boundaries(self):
        ve.spans()
        z = ve.z
        paths = {}

        class Trace(ve.Entry):
            def handoff(self, state, vector):
                super().handoff(state, vector)
                paths[vector] = z.And(*state.facts)

        for kind, (base, _) in ve.PINS.items():
            with self.subTest(kind=kind):
                paths.clear()
                result = Trace(ve.decode(BODY, base), base).run()
                self.assertEqual((result["words"], result["frame"]), (82, 448))
                self.assertEqual(len(result["rejections"]), 8)

                def check_path(lengths, expected):
                    replacements = list(zip(ve.mem.LENGTHS, map(ve.const, lengths), strict=True))
                    taken = [v for v, path in paths.items()
                             if z.is_true(ve.mem.evaluate(path, replacements))]
                    self.assertEqual(taken, expected)

                for n in (0, 1, 255, 256, 65535, 65536, 1 << 32, (1 << 64) - 1):
                    check_path([n]*8, [n >= 256] if n <= 65535 else [])
                for i in range(1, 8):
                    lengths = [256]*8
                    lengths[i] += 1 << 32
                    check_path(lengths, [])

    def test_every_changed_word(self):
        base, _ = ve.PINS["chain"]
        failures = ve.controls(ve.decode(BODY, base), base)
        self.assertEqual(len(failures), 20)

    def test_partial_or_corrupt_save(self):
        base, _ = ve.PINS["slices"]
        proof = ve.Entry(ve.decode(BODY, base), base)
        s = ve.return_frame()
        del s.memory[447]
        with self.assertRaisesRegex(ValueError, "uninitialized byte"):
            proof.step(s, 51)
        s = ve.return_frame()
        s.write(288, ve.const(42, 8))
        with self.assertRaisesRegex(ValueError, "corrupt frame"):
            proof.saved(s)

    def test_reject_bad_inputs(self):
        with self.assertRaisesRegex(ValueError, "wrong batch length"):
            ve.decode(BODY[:-4], 0)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "measure"
            path.write_bytes(bytes(0x100001))
            with self.assertRaisesRegex(ValueError, "grouped image"):
                ve.audit(path, "chain")
            with self.assertRaisesRegex(ValueError, "unknown driver"):
                ve.audit(path, "other")
            link = path.with_name("alias")
            link.symlink_to(path)
            path.write_bytes(BODY)
            with self.assertRaisesRegex(ValueError, "grouped image"):
                ve.audit(link, "slices")


if __name__ == "__main__":
    unittest.main()
