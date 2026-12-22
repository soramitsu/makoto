"""Check complementary extract schedules with synthetic words and optional Metal."""
import os
from pathlib import Path
from random import Random
import re
import struct
import subprocess
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import autotune, extract_pressure as ep, paired_extract, test_paired_extract as fixtures
else:
    import autotune
    import extract_pressure as ep
    import paired_extract
    import test_paired_extract as fixtures


example = fixtures.example
SIDES = {"xor": (0, 1), "first": (0,), "second": (1,),
         "split": (0, 1), "low": (0,), "high": (1,)}
EDGES = (0, 1, (1 << 31), example.WORD, 1 << 32, 1 << 63, example.MASK)


def element(n):
    return """    {
        const uint mk_value4 = mk_value0 ^ mk_value2;
        const uint mk_value5 = mk_value1 ^ mk_value3;
        const uint mk_value6 = uint(as_type<ulong>(uint2(mk_value4, mk_value5)) >> N);
        const uint mk_value7 = uint(as_type<ulong>(uint2(mk_value5, mk_value4)) >> N);
    }""".replace(">> N", f">> {n}")


def evaluate(text, x, y):
    """Interpret the emitted expressions as little-endian pairs of uints."""
    words = {"mk_value0": x & example.WORD, "mk_value1": x >> 32,
             "mk_value2": y & example.WORD, "mk_value3": y >> 32}

    def operand(expr):
        if expr in words:
            return words[expr]
        m = re.fullmatch(r"uint\(as_type<ulong>\(uint2\((mk_value\d+), (mk_value\d+)\)\)"
                         r" >> (\d+)\)", expr)
        if m:
            return (words[m[1]] | (words[m[2]] << 32)) >> int(m[3])
        return example.evaluate(expr, words, {})

    for line in text.splitlines()[1:-1]:
        dest, expr = line.removeprefix("        const uint ").removesuffix(";").split(" = ")
        value = 0
        for term in expr.split(" ^ "):
            value ^= operand(term)
        words[dest] = value & example.WORD
    return words["mk_value6"] | (words["mk_value7"] << 32)


def scheduled_module():
    module = example.module(31).replace("ulong a, ulong b)", "ulong a, ulong b, device ulong *out)")
    module = module.replace(example.TAIL, """    out[0] = v10[0];
    out[1] = v11[1];
    return 0;
}
""")
    return "#include <metal_stdlib>\nusing namespace metal;\n" + paired_extract.lower(
        module, carry="left", prologue=False) + """
kernel void mk_map(device const ulong *inputs [[buffer(0)]],
                   device ulong *outputs [[buffer(1)]],
                   constant uint &count [[buffer(2)]],
                   uint i [[thread_position_in_grid]]) {
    if (4*i >= count) return;
    mk_entry(inputs[2*i], inputs[2*i+1], outputs+2*i);
}
"""


class ExtractPressure(unittest.TestCase):
    def test_all_distances_and_both_sides_match_full_width_rotation(self):
        self.assertCountEqual(ep.POLICIES, SIDES)
        pairs = [(x, y) for x, y in zip(EDGES, reversed(EDGES))]
        pairs.extend([(0, 0), (example.MASK, 0), (0x123456789abcdef0, 0xfedcba9876543210)])
        for n in range(1, 32):
            source = element(n)
            for policy, sides in SIDES.items():
                with self.subTest(n=n, policy=policy):
                    text, count = ep.lower(source, policy, iter([n]))
                    self.assertEqual(count, len(sides))
                    for side in (0, 1):
                        line = text.splitlines()[3+side]
                        if side in sides:
                            self.assertIn(" ^ " if policy in ("xor", "first", "second") else " | ", line)
                        else:
                            self.assertEqual(line, source.splitlines()[3+side])
                    for x, y in pairs:
                        value = x ^ y
                        expected = ((value >> n) | (value << (64-n))) & example.MASK
                        self.assertEqual(evaluate(text, x, y), expected)

    def test_phase_restarts_per_shift_and_element(self):
        source = paired_extract.lower(fixtures.mixed(), carry="left", prologue=False)
        # Two elements each contain shifts 16, 8, 16, 8 in that order.
        for phase in (0, 1):
            text, count = ep.lower(source, "split", (8, 16), period=3, phase=phase)
            self.assertEqual(count, 8)
            changed = [before for before, after in zip(source.splitlines(), text.splitlines(), strict=True)
                       if before != after]
            pairs = [line for line in source.splitlines() if "uint(as_type<ulong>(uint2(" in line]
            self.assertEqual(changed, [line for i, line in enumerate(pairs) if i//4 % 2 == phase])
        self.assertEqual(ep.lower(source, "split", [8], period=3, phase=2), (source, 0))
        self.assertEqual(ep.lower(source, "xor", [8]), (source, 0))
        self.assertEqual(ep.lower(source, "xor", [16])[1], 8)
        self.assertEqual(ep.lower(source, "low", [16], period=256, phase=255), (source, 0))

    def test_skip_opaque_blocks_and_never_share_xor_sources(self):
        complete = element(1)
        incomplete = complete.replace("mk_value1 ^ mk_value3", "mk_value1 + mk_value3")
        expected, count = ep.lower(complete, "xor", [1])
        self.assertEqual(ep.lower(complete+"\n"+incomplete, "xor", [1]),
                         (expected+"\n"+incomplete, count))
        for source in (example.module(1), complete.replace("    {", "    if (x) {"),
                       complete.replace("    {", "    {\n        return;")):
            self.assertEqual(ep.lower(source, "split", [1]), (source, 0))

    def test_incomplete_and_mismatched_pairs(self):
        source = element(1)
        for bad in (source.replace(">> 1", ">> 2", 1),
                    source.replace("mk_value5, mk_value4", "mk_value4, mk_value5"),
                    source.replace("uint(as_type<ulong>(uint2(mk_value4, mk_value5)) >> 1)", "0u"),
                    element(32)):
            with self.subTest(source=bad), self.assertRaises(ValueError):
                ep.lower(bad, "split", [1])

    def test_invalid_options(self):
        for args in (dict(policy="all"), dict(shifts=[]), dict(shifts=[True]), dict(shifts=[1.0]),
                     dict(shifts=[0]), dict(shifts=[1, 32]), dict(period=0), dict(period=257),
                     dict(period=True), dict(period=1.0), dict(phase=True), dict(phase=-1),
                     dict(period=2, phase=2), dict(phase=0.0)):
            with self.subTest(args=args), self.assertRaises(ValueError):
                ep.lower(element(1), **dict({"policy": "xor", "shifts": [1]}, **args))

    def test_generated_kernel_has_two_pairs_per_element(self):
        source = scheduled_module()
        for policy, sides in SIDES.items():
            for phase in (0, 1):
                self.assertEqual(ep.lower(source, policy, [31], period=2, phase=phase)[1], 2*len(sides))


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for GPU tests")
class ExtractPressureGPU(unittest.TestCase):
    def test_six_policies_against_python_with_partial_threadgroup(self):
        source = scheduled_module()
        rng = Random(56)
        pairs = [(x, y) for x in EDGES for y in EDGES]
        pairs.extend((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(257))
        expected = b"".join(struct.pack("<QQ", example.reference(x, y, 31)[0],
                                       example.reference(y, x, 31)[1]) for x, y in pairs)
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            runner = autotune.runner(folder)
            src = folder / "inputs.bin"
            src.write_bytes(b"".join(struct.pack("<QQ", x, y) for x, y in pairs))
            for i, (policy, sides) in enumerate(SIDES.items()):
                with self.subTest(policy=policy):
                    text, count = ep.lower(source, policy, [31], period=2, phase=i % 2)
                    self.assertEqual(count, 2*len(sides))
                    library = autotune.compile_library(text, folder / policy)
                    dst = folder / (policy + ".bin")
                    subprocess.check_output([runner, library, "64", str(4*len(pairs)), "1",
                                             src, dst, "4", "1"])
                    self.assertEqual(dst.read_bytes(), expected)


if __name__ == "__main__":
    unittest.main()
