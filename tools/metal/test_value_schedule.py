"""CPU checks for scheduling private array values across helper calls."""
from random import Random
import re
import unittest

if __package__:
    from . import value_schedule as s
else:
    import value_schedule as s


MASK = (1 << 64) - 1
WORD = (1 << 32) - 1
HEADER = """static inline __attribute__((always_inline)) void mk_device_7(thread ulong *v0, thread const ulong *v1) {
    ulong v2;
    bool v3;
    ulong v4;
    ulong v5;
    ulong v6;
    ulong v7;
    ulong v8;
    v2 = ulong(0ul);
    v3 = v2 < ulong(2ul);
"""
BLOCK = """    v4 = v0[v2];
    v5 = v1[v2];
    v6 = v4 + v5;
    v0[v2] = v6;
    v5 = v1[v2];
    v7 = v6 ^ v5;
    v8 = ROTATE;
    v0[v2] = v8;
    v2 = v2 + ulong(1ul);
    v3 = v2 < ulong(2ul);
"""
ENTRY = """    return;
}
static inline __attribute__((always_inline)) uint mk_entry(ulong a, ulong b) {
    ulong v10[2];
    ulong v11[2];
    v10[0] = a;
    v10[1] = b;
    v11[0] = b;
    v11[1] = a;
"""
CALLS = """    mk_device_7(v10, v11);
    mk_device_7(v11, v10);
"""
TAIL = """    return uint(v10[0] ^ v11[1]);
}
"""


def module(rotation=16, calls=CALLS):
    word = "as_type<uint2>(v7)"
    if rotation == 32:
        rhs = f"as_type<ulong>({word}.yx)"
    else:
        a, b = word, word + ".yx"
        if rotation > 32:
            a, b = b, a
        n = rotation % 32
        rhs = f"as_type<ulong>(({a} >> {n}) | ({b} << {32-n}))"
    return HEADER + BLOCK.replace("ROTATE", rhs)*2 + ENTRY + calls + TAIL


def reference(a, b, rotation):
    # Compute entirely in full-width integers, one call at a time.
    def update(x, y):
        z = ((x+y) & MASK) ^ y
        return ((z >> rotation) | (z << (64-rotation))) & MASK
    a = update(a, b)
    return a, update(b, a)


def evaluate(expr, words, arrays):
    """Interpret just the emitted uint expressions. Fail on an unknown form."""
    if m := re.fullmatch(r"as_type<uint2>\((v\d+)\[mk_element\]\)\.([xy])", expr):
        return arrays[m[1]] >> (32 if m[2] == "y" else 0)
    x, y = (words[key] for key in re.findall(r"mk_value\d+", expr))
    shape = re.sub(r"mk_value\d+", "@", expr)
    if shape == "@ + @":
        return x+y
    if shape == "@ ^ @":
        return x^y
    if shape == "uint(@ > ~@)":
        return int(x > (WORD ^ y))
    if shape == "uint(@ < @)":
        return int(x < y)
    if shape == "as_type<uint>(ushort2(ushort(@ >> 16), ushort(@)))":
        return (x >> 16) + ((y & 65535) << 16)
    if m := re.fullmatch(r"\(@ >> (\d+)\) \| \(@ << (\d+)\)", shape):
        return (x >> int(m[1])) | (y << int(m[2]))
    raise AssertionError(expr)


def run_lane(body, a, b):
    arrays = {"v10": a, "v11": b}
    words, stores = {}, {}
    for row in body.splitlines():
        if m := re.fullmatch(r"        const uint (mk_value\d+) = (.+);", row):
            if m[1] in words or stores:
                raise AssertionError(row)
            words[m[1]] = evaluate(m[2], words, arrays) & WORD
        elif m := re.fullmatch(r"        (v\d+)\[mk_element\] = as_type<ulong>"
                               r"\(uint2\((mk_value\d+), (mk_value\d+)\)\);", row):
            if m[1] in stores:
                raise AssertionError(row)
            stores[m[1]] = words[m[2]] | (words[m[3]] << 32)
        else:
            raise AssertionError(row)
    arrays.update(stores)
    return arrays["v10"], arrays["v11"]


class ValueSchedule(unittest.TestCase):
    def loop_body(self, source, calls=CALLS, **options):
        prefix, suffix = source.split(calls)
        prefix = prefix.partition("}\n")[2]
        prefix += ("    #pragma unroll\n"
                   "    for (uint mk_element = 0; mk_element < 2u; ++mk_element) {\n")
        suffix = "    }\n" + suffix
        text = s.lower(source, expand=False, **options)
        self.assertTrue(text.startswith(prefix))
        self.assertTrue(text.endswith(suffix))
        return text[len(prefix):-len(suffix)]

    def test_default_expansion_and_shared_helper(self):
        source = module()
        body = self.loop_body(source)
        lanes = "".join("    {\n" + body.replace("[mk_element]", f"[{i}]") + "    }\n"
                        for i in range(2))
        self.assertEqual(s.lower(source), ENTRY.partition("}\n")[2] + lanes + TAIL)
        other = "void extra(thread ulong *x) { mk_device_7(x, x); }\n"
        self.assertEqual(s.lower(source + other), source.replace(CALLS, lanes) + other)

    def test_two_calls_against_full_width_arithmetic(self):
        rng = Random(72)
        pairs = [(0, 0), (1, WORD), (WORD, WORD), (MASK, 1), (MASK, MASK),
                 (1 << 63, 1 << 63), (1 << 32, WORD), (1, 0)]
        pairs.extend((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(8))
        for carry, window in (("left", 1), ("right", 24), ("early", 1024)):
            for rotation in (1, 16, 31, 32, 33, 48, 63):
                for half in (False, True):
                    with self.subTest(carry=carry, rotation=rotation, half=half):
                        body = self.loop_body(module(rotation), window=window, half=half, carry=carry)
                        self.assertEqual("ushort2" in body, half and rotation in (16, 48))
                        self.assertEqual(" > ~" in body, carry == "early")
                        for a, b in pairs:
                            self.assertEqual(run_lane(body, a, b), reference(a, b, rotation))

    def test_reload_through_aliased_argument(self):
        # The second load through v1 must see the store through v0. Their
        # XOR is zero, which becomes the second call's input.
        calls = CALLS.replace("(v10, v11)", "(v10, v10)")
        body = self.loop_body(module(32, calls), calls)
        a, b = 0x12345678, 0xFEDCBA9876543210
        self.assertEqual(run_lane(body, a, b), (0, 0x76543210FEDCBA98))

    def test_pressure_order_prunes_dead_values_and_preserves_dependencies(self):
        nodes = [s.Node("input", ()) for _ in range(4)]
        nodes.extend((s.Node("a", (0, 1)), s.Node("b", (2, 3)), s.Node("dead", (3, 4))))
        self.assertEqual(s.order(nodes, {4, 5}, 1), list(range(6)))
        self.assertEqual(s.order(nodes, {4, 5}, 24), [0, 1, 4, 2, 3, 5])
        nodes.append(s.Node("repeat", (4, 4)))
        self.assertEqual(s.order(nodes, {7}, 24), [0, 1, 4, 7])
        for bad, root in (([s.Node("cycle", (0,))], 0), (nodes, 100)):
            with self.assertRaises(ValueError):
                s.order(bad, {root}, 1)

    def test_carry_dependencies(self):
        for policy in ("left", "right", "early"):
            graph = s.Graph(policy, False)
            a, b = [(graph.op(name+"x"), graph.op(name+"y")) for name in "ab"]
            lo, hi = graph.apply("+", a, b)
            high_sum, carry = graph.nodes[hi].inputs
            self.assertEqual(graph.nodes[high_sum].inputs, (a[1], b[1]))
            expected = {"early": (a[0], b[0]), "left": (lo, a[0]), "right": (lo, b[0])}
            self.assertEqual(graph.nodes[carry].inputs, expected[policy])

    def test_decline_unverified_inputs(self):
        source = module()
        for bad in (
            source.replace("ulong v11[2];", "thread ulong *v11 = v10;"),
            source.replace("ulong v11[2];", "ulong v11[3];"),
            source.replace("v11, v10", "v11"),
            source.replace(CALLS, CALLS.splitlines(True)[0]),
            source.replace(CALLS, CALLS.replace(";\n", ";\n    a = b;\n")),
            source.replace(CALLS, "    if (a)\n" + CALLS),
            source.replace("v0[v2] = v8", "v1[v2] = v8"),
            source.replace("v4 = v0[v2]", "v4 = v0[v8]"),
            source.replace("v4 + v5", "v4 + v8"),
            source.replace("v6 ^ v5", "v6 + v5", 1),
            source.replace("v2 + ulong(1ul)", "v2 + ulong(2ul)"),
            source.replace("<< 16", "<< 17"),
            source.replace(".yx <<", " <<"),
            source.replace("v6 ^ v5", "v6 >> uint(2ul)"),
            source + "// mk_value1",
            source + source,
        ):
            self.assertNotEqual(bad, source)
            with self.subTest(source=bad), self.assertRaises(s.Unsupported):
                s.lower(bad)

    def test_reject_unknown_options(self):
        for key, value in (("carry", "late"), ("half", 1), ("expand", 1), ("window", True),
                           ("window", 0), ("window", 1025), ("window", 1.0)):
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                s.lower(module(), **{key: value})


if __name__ == "__main__":
    unittest.main()
