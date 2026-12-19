"""Grouped chain controls. The fixture is raw instruction data only."""
from importlib.util import find_spec
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

AVAILABLE = all(find_spec(n) is not None for n in ("capstone", "z3", "pypcode", "unicorn"))
if AVAILABLE:
    if __package__:
        from . import vector_caller as vc
        from . import vector_caller_isa as vi
    else:
        import vector_caller as vc
        import vector_caller_isa as vi


# Five exact linked regions. The assertion and counter ranges are laid
# out at their real PCs, retaining gaps in the trace.
RANGES = (
    (0x3080, bytes.fromhex("""
ffc302d1f65708a9f44f09a9fd7b0aa9fd830291f30308aa00e4006fe00302ade00301ade00300ad080040f9
a8031df8a8c300d1b4035df8f5ff9f52e0030091e10314aa020080d2e3ff9f5230360094a0031cf8a1831c38
b5031df8bf831d381f0015eba11f00543f1c0072611f0054f5ff9f52e0030091e10314aae2ff9f52e33f1f32
22360094a0031cf8a1831c38b5031df8bf831d381f0015ebe11d00543f1c0072a11d0054e0030091e10314aa
e23f1f32a3ff9f524300a07214360094a0031cf8a1831c38e8ff9f52a8031df8bf831d381f0008eb011c0054
3f1c0072c11b0054e0030091e10314aaa2ff9f524200a072e33f1e3205360094a0031cf8a1831c38e8ff9f52
a8031df8bf831d381f0008eb211a00543f1c0072e1190054e0030091e10314aae23f1e3263ff9f528300a072
f6350094a0031cf8a1831c38e8ff9f52a8031df8bf831d381f0008eb411800543f1c007201180054e0030091
e10314aa62ff9f528200a07243ff9f52a300a072e6350094a0031cf8a1831c38e8ff9f52a8031df8bf831d38
1f0008eb411600543f1c007201160054e0030091e10314aa42ff9f52a200a07223ff9f52c300a072d6350094
a0031cf8a1831c38e8ff9f52a8031df8bf831d381f0008eb411400543f1c007201140054e0030091e10314aa
22ff9f52c200a072e33f1d32c7350094a0031cf8a1831c38e8ff9f52a8031df8bf831d381f0008eb61120054
3f1c007221120054e0030091e10314aae23f1d32e3fe9f520301a072b8350094a0031cf8a1831c38e8ff9f52
a8031df8bf831d381f0008eb811000543f1c007241100054e0030091e10314aae2fe9f520201a072c3fe9f52
2301a072a8350094a0031cf8a1831c38e8ff9f52a8031df8bf831d381f0008eb810e00543f1c0072410e0054
e0030091e10314aac2fe9f522201a072a3fe9f524301a07298350094a0031cf8a1831c38e8ff9f52a8031df8
bf831d381f0008eb810c00543f1c0072410c0054e0030091e10314aaa2fe9f524201a07283fe9f526301a072
88350094a0031cf8a1831c38e8ff9f52a8031df8bf831d381f0008eb810a00543f1c0072410a0054e0030091
e10314aa82fe9f526201a07263fe9f528301a07278350094a0031cf8a1831c38e8ff9f52a8031df8bf831d38
1f0008eb810800543f1c007241080054e0030091e10314aa62fe9f528201a07243fe9f52a301a07268350094
a0031cf8a1831c38e8ff9f52a8031df8bf831d381f0008eb810600543f1c007241060054e0030091e10314aa
42fe9f52a201a07223fe9f52c301a07258350094a0031cf8a1831c38e8ff9f52a8031df8bf831d381f0008eb
810400543f1c007241040054e0030091e10314aa22fe9f52c201a07203488852e301a07248350094a0031cf8
a1831c38e8498852a8031df8bf831d381f0008eb810200543f1c007241020054e82740a9ea2f41a9ec3742a9
ee3f43a9f14344a9e10345a96a2600a96c2e01a96e3602a9683e04a9704603a9600605a9fd7b4aa9f44f49a9
f65748a9ffc30291c0035fd6a00301d1a1c300d1660d0194
""")),
    (0x1098c, bytes.fromhex("""
690002eb82000054e1008052000080d2c0035fd6e80301aa040080d2e10080522afd50d34a0800b50a0940f9
7f000aebe80700540b1540f97f010aeb61feff540b2140f97f010aeb01feff540b2d40f97f010aeba1fdff54
0b3940f97f010aeb41fdff540b4540f97f010aebe1fcff540b5140f97f010aeb81fcff540b5d40f97f010aeb
21fcff54ff8302d1fd7b09a9fd4302910a0540f94a01028b0b1140f94cf07dd36b010c8b0d1d40f9ad010c8b
0e2940f9ce010c8b0f3540f9ef010c8b104140f910020c8b115940f9084d40f908010c8b2c02028bea2701a9
eb2702a9ed2703a9ee2704a9af273ca9b0273da9a8273ea9ac273fa9a84300d1e80300f9e1430091e2830091
e3c30091e4030191a50301d1a6c300d1a78300d1cacf0094e40300aafd7b49a9ff830291e00304aac0035fd6
""")),
    (0x3628, bytes.fromhex("""
ff8300d1fd7b01a9fd430091090040f9e90700f9e023009190feff97fd7b41a9ff830091c0035fd6
""")),
    (0x46a78, bytes.fromhex("""
ff8300d1fd7b01a9fd430091e00700a9a10000d021c00291a60000d0c6a00891b9f6ff97
""")),
    (0x4457c, bytes.fromhex("""
e0030091e2230091e30301aa040080d2510a0014
""")),
    (0x46ed0, bytes.fromhex("""
ff4302d1fd7b08a9fd030291e00700a9e20f01a94800009008e50c9149008052e82702a9c40100b5e8830091
69feffb029412c91e82704a968feffb008c12c91e9030091e92305a9e9430091e92306a9400000f000142291
12000014
""")),
    (0x46f70, bytes.fromhex("""
e1030191e20306aa01000094ff0301d1fd7b03a9fdc30091e08700a9e8230091e88b01a928008052e8530079
e06300918fe7ff97
""")),
    (0x40ddc, bytes.fromhex("""
ffc300d1fd7b02a9fd830091092040a9e9a300a9e00f00f9e0230091acfeff97
""")),
    (0x408a8, bytes.fromhex("""
fd7bbfa9fd03009101000094ff0301d1f44f02a9fd7b03a9fdc30091080040f9090540f98901003708008092
e00f00f9e80300f902a040a90341403904454039e10000b021c01591e0030091e882ff97
""")),
    (0x21494, bytes.fromhex("""
ffc303d1fc6f09a9fa670aa9f85f0ba9f6570ca9f44f0da9fd7b0ea9fd830391e08700a9e20f00f9e90100f0
294133912a008052
""")),
    (0x214c8, bytes.fromhex("""
29012af8e921f8b7f70304aaf30303aae80300aae00100f000003091090040f920013fd6
""")),
    (0x21908, bytes.fromhex("""
e86300910900009029c13091e82703a9e823009189ffffd029c12c91e82704a9810100b021f42191248b0094
""")),
)


def image_text():
    data = bytearray(0x4b058)
    for start, raw in RANGES:
        data[start:start+len(raw)] = raw
    return bytes(data)


@unittest.skipUnless(AVAILABLE, "requires the external architecture tools")
class CallerTests(unittest.TestCase):
    def test_caller_and_layout(self):
        result = vc._callers(image_text())
        self.assertEqual(result["words"], 358)
        self.assertEqual((result["guard_paths"], result["failure_edges"], result["success"]),
                         (11, 32, 1))
        self.assertEqual(len(result["calls"]), 16)
        self.assertEqual(result["calls"][-1], [983025, 1000000])
        self.assertEqual(len(result["accesses"]), 146)
        self.assertEqual(vc._layout(result["accesses"], 1088),
                         dict(stack_bytes=1456, panic_bytes=816, batch_bytes=1088, separated_pairs=33))
        with self.assertRaisesRegex(ValueError, "batch depth"):
            vc._layout(result["accesses"], 544)
        with self.assertRaisesRegex(ValueError, "frame escape"):
            vc._layout([*result["accesses"], ("adapter", 2, "stack", 160, 8, True)], 1088)

    def test_moved_code(self):
        data = image_text()
        self.assertEqual(vc._canonical(data),
                         [0x34e0, 0x46a88, 0x46a90, 0x46a98, 0x4458c, 0x46ee8, 0x46efc,
                          0x46f20, 0x46f24, 0x46fa0, 0x21928, 0x2192c])
        # Every individual fetched instruction must affect the comparison,
        # including unconditional edges and both paths after the atomic.
        visited = set()
        for start, raw in RANGES:
            for pc in range(start, start+len(raw), 4):
                with self.subTest(pc=hex(pc)), self.assertRaises(ValueError):
                    visited.add(pc)
                    changed = bytearray(data)
                    changed[pc] ^= 1
                    vc._canonical(changed)
        self.assertEqual(len(visited), 479)

    def test_assertion_and_boundary_calls(self):
        data = image_text()
        state = vc._handler(data)
        vc._counter(data, state)
        for pc, reason in ((0x214c8, "unknown atomic operation"), (0x21930, "diagnostic target"),
                           (0x214e8, "resolver target")):
            changed = bytearray(data)
            if pc == 0x214c8:
                changed[pc+2] ^= 1
            else:
                changed[pc] ^= 32 if pc == 0x214e8 else 1
            with self.subTest(pc=hex(pc)), self.assertRaisesRegex(ValueError, reason):
                vc._counter(bytes(changed), state)
        changed = bytearray(data)
        changed[0x46a98] ^= 1
        with self.assertRaisesRegex(ValueError, "wrong handler edge"):
            vc._handler(bytes(changed))

    def test_invalid_inputs(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "measure"
            path.write_bytes(bytes(0x100001))
            with self.assertRaisesRegex(ValueError, "invalid grouped chain image"):
                vc.audit(path, "chain")
            with self.assertRaisesRegex(ValueError, "expected chain driver"):
                vc.audit(path, "slices")

    def test_independent_word_changes(self):
        # Keep the symbolic effects fixed and change only what SLEIGH sees.
        # A stale comparison must reject even a branch to the next word.
        data = image_text()
        model = vi.sl.Model()
        for pc, mask in ((0x34e0, 1), (0x46a88, 1 << 29), (0x214c8, 1 << 16),
                         (0x214e8, 1 << 5), (0x21930, 1)):
            effect = vc.rt.instruction(data, pc)
            raw = data[pc:pc+4]
            vi.sl.compare(model, raw, effect)
            changed = (int.from_bytes(raw, "little") ^ mask).to_bytes(4, "little")
            with self.subTest(pc=hex(pc)), self.assertRaises(vi.sl.Difference):
                vi.sl.compare(model, changed, effect)


if __name__ == "__main__":
    unittest.main()

