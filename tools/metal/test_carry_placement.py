"""Unsigned scalar carry placement on synthetic sums, with optional Metal replay."""
import ast
import operator
import os
from pathlib import Path
from random import Random
import re
import struct
import subprocess
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import autotune, carry_placement as cp, carry_sites as cs
else:
    import autotune
    import carry_placement as cp
    import carry_sites as cs


WORD, MASK = (1 << 32)-1, (1 << 64)-1
SITE = (0, "mk_value6")
FUSED = ("select", "biased", "complement", "negate")
POLICIES = ("swap", "early", "mask", "majority", "propagate", "half", "pop", "high",
            "sign", "reverse", "split", *FUSED)
INPUTS = """    {
        const uint mk_value0 = uint(a);
        const uint mk_value1 = uint(a >> 32);
        const uint mk_value2 = uint(b);
        const uint mk_value3 = uint(b >> 32);
"""
STORE = """        v0[0] = as_type<ulong>(uint2(mk_value4, mk_value7));
    }"""
BLOCK = INPUTS + """        const uint mk_value4 = mk_value0 + mk_value2;
        const uint mk_value5 = mk_value1 + mk_value3;
        const uint mk_value6 = uint(mk_value4 < mk_value0);
        const uint mk_value7 = mk_value5 + mk_value6;
""" + STORE


def pairs():
    edges = (0, 1, 0xffff, 0x10000, 0x7fffffff, 1 << 31, WORD-1, WORD, 1 << 32,
             1 << 63, MASK-WORD, MASK-1, MASK)
    rng = Random(57)
    return [(x, y) for x in edges for y in edges] + [
        (rng.getrandbits(64), rng.getrandbits(64)) for _ in range(97)]


OPS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.BitAnd: operator.and_,
       ast.BitOr: operator.or_, ast.BitXor: operator.xor, ast.RShift: operator.rshift,
       ast.Lt: operator.lt, ast.Gt: operator.gt, ast.GtE: operator.ge}
CALLS = {"uint": lambda x: int(x) & WORD, "ulong": lambda x: x & MASK,
         "select": lambda a, b, flag: b if flag else a, "popcount": int.bit_count,
         "reverse_bits": lambda x: int(f"{x:032b}"[::-1], 2)}


def evaluate(node, values):
    """Interpret only the emitted operators. Retain the full sum for ulong shifts."""
    if isinstance(node, ast.Name):
        return values[node.id]
    if isinstance(node, ast.Constant):
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Invert):
        return ~evaluate(node.operand, values) & WORD
    if isinstance(node, ast.BinOp):
        return OPS[type(node.op)](evaluate(node.left, values), evaluate(node.right, values))
    if isinstance(node, ast.Compare):
        op, = node.ops
        rhs, = node.comparators
        return OPS[type(op)](evaluate(node.left, values), evaluate(rhs, values))
    if isinstance(node, ast.Call):
        return CALLS[node.func.id](*(evaluate(arg, values) for arg in node.args))
    raise AssertionError(ast.dump(node))


def program(block):
    if not block.startswith(INPUTS) or not block.endswith(STORE):
        raise AssertionError("changed inputs or writeback")
    rows = []
    for line in block[len(INPUTS):-len(STORE)].splitlines():
        name, expr = line.removeprefix("        const uint ").removesuffix(";").split(" = ")
        rows.append((name, ast.parse(re.sub(r"(?<=\d)u\b", "", expr), mode="eval").body))

    def run(a, b):
        values = dict(mk_value0=a & WORD, mk_value1=a >> 32, mk_value2=b & WORD, mk_value3=b >> 32)
        for name, tree in rows:
            values[name] = evaluate(tree, values) & WORD
        return values["mk_value4"] | (values["mk_value7"] << 32)
    return run


def kernel():
    cases = "\n".join(f"    case {i}u:\n{BLOCK}\n    break;" for i in range(len(POLICIES)))
    source = """#include <metal_stdlib>
using namespace metal;
kernel void mk_map(device const ulong *inputs [[buffer(0)]],
                   device ulong *outputs [[buffer(1)]],
                   constant uint &count [[buffer(2)]],
                   uint i [[thread_position_in_grid]]) {
    if (2*i >= count) return;
    ulong a = inputs[2*i], b = inputs[2*i+1];
    device ulong *v0 = outputs + i;
""" + f"    switch (i % {len(POLICIES)}u) {{\n" + cases + "\n    }\n}\n"
    return cp.lower(source, {(i, SITE[1]): policy for i, policy in enumerate(POLICIES)})


class CarryPlacement(unittest.TestCase):
    def test_all_policies_against_full_width_addition(self):
        self.assertCountEqual(cp.POLICIES, POLICIES)
        data = pairs()
        swapped = cs.flip(BLOCK, [SITE])
        double = BLOCK.replace(" + mk_value2;", " + mk_value0;").replace(" + mk_value3;", " + mk_value1;")
        self.assertEqual(cs.flip(double, [SITE]), double)
        for policy in POLICIES:
            for block in (BLOCK, swapped, double):
                with self.subTest(policy=policy, block=block):
                    text = cp.lower(block, {SITE: policy})
                    if block != double or policy != "swap":
                        self.assertNotEqual(text, block)
                    self.assertEqual("mk_value6" not in text, policy in FUSED)
                    run = program(text)
                    for a, b in data:
                        self.assertEqual(run(a, b), (a + (a if block == double else b)) & MASK)

    def test_site_addresses_are_local_and_independent(self):
        source = "prefix\n" + BLOCK + "\n" + BLOCK + "\nsuffix"
        second = (1, SITE[1])
        self.assertEqual(list(cs.enumerate_sites(source)), [SITE, second])
        other = BLOCK.replace("< mk_value0", "< mk_value2")
        flipped = cs.flip(source, iter([second]))
        self.assertEqual(flipped, "prefix\n" + BLOCK + "\n" + other + "\nsuffix")
        self.assertEqual(cs.flip(flipped, [second]), source)
        self.assertEqual(cp.lower(source, {second: "swap"}), flipped)
        self.assertEqual(cp.lower(source, {}), source)
        self.assertEqual(cp.lower(source, {SITE: "sign", second: "propagate"}),
                         "prefix\n" + cp.lower(BLOCK, {SITE: "sign"}) + "\n"
                         + cp.lower(BLOCK, {SITE: "propagate"}) + "\nsuffix")
        self.assertEqual(kernel().count(STORE), len(POLICIES))

    def test_unverified_additions_and_ssa_reuse(self):
        for bad in (BLOCK.replace("mk_value0 + mk_value2", "mk_value0 ^ mk_value2"),
                    BLOCK.replace("< mk_value0", "< mk_value1"),
                    BLOCK.replace(" + mk_value2;", " + mk_value99;"),
                    BLOCK.replace(" + mk_value2;", " + mk_value4;"),
                    BLOCK.replace(" + mk_value2;", " + mk_value5;"),
                    BLOCK.replace(" + mk_value2;", " + mk_value6;"),
                    BLOCK.replace("mk_value5 =", "mk_value4 =")):
            with self.subTest(block=bad), self.assertRaises(ValueError):
                list(cs.enumerate_sites(bad))

    def test_selectors_must_identify_an_existing_site(self):
        for key in ((False, SITE[1]), (0.0, SITE[1]), (1, SITE[1]), (-1, SITE[1]), (0, "mk_value5")):
            with self.subTest(key=key):
                with self.assertRaises(ValueError):
                    cp.lower(BLOCK, {key: "sign"})
                with self.assertRaises(ValueError):
                    cs.flip(BLOCK, [key])
        with self.assertRaises(ValueError):
            cp.lower(BLOCK, {SITE: "unknown"})
        # Validate each supplied key before a dict can coalesce False, 0.0 and 0.
        for duplicate in (SITE, (False, SITE[1]), (0.0, SITE[1])):
            with self.assertRaises(ValueError):
                cp.lower(BLOCK, [(SITE, "sign"), (duplicate, "swap")])
        for bad in (BLOCK.replace("    {", "    if (a) {"), BLOCK.replace("uint(a);", "uint(a);\n        return;")):
            self.assertEqual(list(cs.enumerate_sites(bad)), [])
            with self.assertRaises(ValueError):
                cp.lower(bad, {SITE: "propagate"})

    def test_fused_forms_require_adjacent_single_use_high_sum(self):
        for bad in (BLOCK.replace("mk_value5 + mk_value6", "mk_value6 + mk_value5"),
                    BLOCK.replace("mk_value5 + mk_value6", "mk_value6 + mk_value6"),
                    BLOCK.replace("mk_value5 + mk_value6", "mk_value7 + mk_value6"),
                    BLOCK.replace("mk_value5 + mk_value6", "mk_value99 + mk_value6"),
                    BLOCK.replace("mk_value5 + mk_value6", "mk_value5 ^ mk_value6"),
                    BLOCK.replace(STORE, "        const uint mk_value8 = mk_value6;\n" + STORE),
                    BLOCK.replace("        const uint mk_value7", "        const uint mk_value8 = 0u;\n"
                                  "        const uint mk_value7")):
            for policy in FUSED:
                with self.subTest(block=bad, policy=policy), self.assertRaises(ValueError):
                    cp.lower(bad, {SITE: policy})

    def test_fused_flag_cannot_be_reintroduced_by_a_later_rewrite(self):
        # The second test uses the base of the high sum. Swapping its operands
        # would introduce a new use of the flag removed by a fused first site.
        source = BLOCK.replace(STORE, "        const uint mk_value8 = uint(mk_value7 < mk_value5);\n" + STORE)
        next_site = (0, "mk_value8")
        self.assertEqual(list(cs.enumerate_sites(source)), [SITE, next_site])
        valid = cp.lower(source, {SITE: "sign", next_site: "swap"})
        self.assertIn("mk_value8 = uint(mk_value7 < mk_value6)", valid)
        for policy in FUSED:
            with self.subTest(policy=policy), self.assertRaises(ValueError):
                cp.lower(source, {SITE: policy, next_site: "swap"})


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for GPU tests")
class CarryPlacementGPU(unittest.TestCase):
    def test_every_policy_in_one_partial_grid(self):
        # Each consecutive group of threads tests all policies on the same sum.
        rows = [(a, b) for a, b in pairs() for _ in POLICIES]
        expected = b"".join(struct.pack("<Q", (a+b) & MASK) for a, b in rows)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            runner = autotune.runner(root)
            lib = autotune.compile_library(kernel(), root / "carries")
            src, dst = root / "inputs.bin", root / "outputs.bin"
            src.write_bytes(b"".join(struct.pack("<QQ", a, b) for a, b in rows))
            subprocess.check_output([runner, lib, "64", str(2*len(rows)), "1", src, dst, "2", "2"])
            self.assertEqual(dst.read_bytes(), expected)


if __name__ == "__main__":
    unittest.main()
