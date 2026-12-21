"""CPU checks for lowering a 64-bit add with a shifted high word."""
import os
from pathlib import Path
from random import Random
import re
import struct
import subprocess
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import autotune, high_word
else:
    import autotune
    import high_word


WORD, MASK = (1 << 32) - 1, (1 << 64) - 1
HEADER = """static inline __attribute__((always_inline)) uint mk_entry(ulong a, ulong b) {
    ulong v0;
    ulong v1;
    ulong v2;
    ulong v3;
    v0 = a;
    v1 = b;
    v2 = b;
    v3 = a;
"""
SHIFT = "    v0 = v1 << uint(32ul);\n"
ADD = "    v2 = v3 + v0;\n"
TAIL = """    return uint(v0 ^ v1 ^ v2 ^ v3);
}
"""
SOURCE = HEADER + SHIFT + ADD + TAIL


def decode(line, vector):
    """Bind the inputs of the actual generated Metal expression."""
    if vector:
        m = re.fullmatch(r"    (v\d+) = as_type<ulong>\(as_type<uint2>\((v\d+)\)"
                         r" \+ uint2\(0u, uint\((v\d+)\)\)\);", line)
    else:
        m = re.fullmatch(r"    (v\d+) = as_type<ulong>\(uint2\(uint\((v\d+)\),"
                         r" uint\(\2 >> 32\) \+ uint\((v\d+)\)\)\);", line)
    if not m:
        raise AssertionError(line)
    return m.groups()


class HighWord(unittest.TestCase):
    def test_components_match_full_width_add_and_preserve_other_locals(self):
        edges = (0, 1, WORD, WORD+1, 1 << 63, MASK-WORD, MASK-1, MASK)
        pairs = [(x, y) for x in edges for y in edges]
        rng = Random(56)
        pairs.extend((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(32))
        for vector in (True, False):
            for dest in ("v0", "v1", "v2", "v3"):
                for base in ("v1", "v3"):
                    with self.subTest(vector=vector, dest=dest, base=base):
                        source = HEADER + SHIFT + f"    {dest} = {base} + v0;\n" + TAIL
                        text, count = high_word.lower(source, vector=vector)
                        self.assertEqual(count, 1)
                        self.assertTrue(text.startswith(HEADER + SHIFT))
                        self.assertTrue(text.endswith(TAIL))
                        line = text[len(HEADER + SHIFT):-len(TAIL)].removesuffix("\n")
                        target, lhs, rhs = decode(line, vector)
                        self.assertEqual((target, lhs, rhs), (dest, base, "v1"))
                        for a, b in pairs:
                            state = dict(v0=(b << 32) & MASK, v1=b, v2=b, v3=a)
                            expected = state.copy()
                            expected[dest] = (state[base] + state["v0"]) & MASK
                            low = state[lhs] & WORD
                            high = ((state[lhs] >> 32) + (state[rhs] & WORD)) & WORD
                            state[target] = low | (high << 32)
                            self.assertEqual(state, expected)

    def test_skip_shift_that_overwrites_an_input(self):
        for source in (SOURCE.replace("v1 <<", "v0 <<"),
                       SOURCE.replace("v3 + v0", "v0 + v0")):
            for vector in (True, False):
                self.assertEqual(high_word.lower(source, vector=vector), (source, 0))

    def test_shift_must_run_before_add_and_use_unshadowed_locals(self):
        # When a == 0 the shift is skipped. The add still reads the old v0.
        conditional = HEADER + "    if (a != 0ul)\n" + SHIFT + ADD + TAIL
        # The outer ulong declaration cannot establish the inner v3's type.
        shadowed = HEADER + "    {\n        uint v3 = 1u;\n" + SHIFT + ADD + "    }\n" + TAIL
        # Nor can a later nested declaration establish a type for a previous use.
        suffix = "    {\n    ulong v3;\n    }\n" + TAIL
        later = HEADER.replace("ulong v3;", "uint v3;") + SHIFT + ADD + suffix
        for source in (conditional, shadowed, later):
            for vector in (True, False):
                with self.subTest(source=source, vector=vector):
                    self.assertEqual(high_word.lower(source, vector=vector), (source, 0))
        text, count = high_word.lower(HEADER + SHIFT + ADD + suffix)
        self.assertEqual(count, 1)
        self.assertTrue(text.endswith(suffix))

    def test_require_declared_unsigned_scalars_and_exact_pair(self):
        for name in ("v0", "v1", "v2", "v3"):
            for decl in ("", f"uint {name};", f"long {name};", f"ulong {name}[2];"):
                source = SOURCE.replace(f"ulong {name};", decl)
                self.assertEqual(high_word.lower(source), (source, 0))
        for source in (SOURCE.replace("32ul", "31ul"), SOURCE.replace("32ul", "33ul"),
                       SOURCE.replace("v3 + v0", "v3 + v1"), SOURCE.replace("<<", ">>"),
                       SOURCE.replace("v3 + v0", "v0 + v3"),
                       SOURCE.replace(ADD, "    v1 = a;\n" + ADD),
                       SOURCE.replace("mk_entry", "mk_other"), SOURCE*2, SOURCE[:-2]):
            self.assertEqual(high_word.lower(source), (source, 0))

    def test_only_entry_rewritten_and_reapplication_is_stable(self):
        other = SOURCE.replace("mk_entry", "mk_other")
        source = other + SOURCE.replace(SHIFT + ADD, (SHIFT + ADD)*2) + other
        text, count = high_word.lower(source)
        self.assertEqual(count, 2)
        self.assertEqual(text.count("uint2(0u, uint(v1))"), 2)
        self.assertTrue(text.startswith(other + HEADER))
        self.assertTrue(text.endswith(TAIL + other))
        self.assertEqual(high_word.lower(text, vector=False), (text, 0))

    def test_strict_options(self):
        for bad in (None, 0, 1, "vector"):
            with self.assertRaises(ValueError):
                high_word.lower(SOURCE, vector=bad)


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for GPU tests")
class HighWordGPU(unittest.TestCase):
    def test_both_forms_wrap_and_leave_shift_observable(self):
        # The shifted value has a second consumer. Keep it when changing the add.
        entry = HEADER.replace("ulong b)", "ulong b, device ulong *out)") + SHIFT + ADD
        source = "#include <metal_stdlib>\nusing namespace metal;\n" + entry + """
    out[0] = v2;
    out[1] = v0;
    return 0;
}
kernel void mk_map(device const ulong *inputs [[buffer(0)]],
                   device ulong *outputs [[buffer(1)]],
                   constant uint &count [[buffer(2)]],
                   uint i [[thread_position_in_grid]]) {
    if (4*i >= count) return;
    mk_entry(inputs[2*i], inputs[2*i+1], outputs+2*i);
}
"""
        edges = (0, 1, WORD, WORD+1, MASK-WORD, MASK)
        pairs = [(x,y) for x in edges for y in edges]
        rng = Random(56)
        pairs.extend((rng.getrandbits(64),rng.getrandbits(64)) for _ in range(257))
        expected = b"".join(struct.pack("<QQ",(x+(y<<32))&MASK,(y<<32)&MASK) for x,y in pairs)
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            runner = autotune.runner(folder)
            src = folder/"inputs.bin"
            src.write_bytes(b"".join(struct.pack("<QQ",x,y) for x,y in pairs))
            for vector in (False,True):
                with self.subTest(vector=vector):
                    text,n = high_word.lower(source,vector=vector)
                    self.assertEqual(n,1)
                    library = autotune.compile_library(text,folder/str(vector))
                    dst = folder/(str(vector)+".bin")
                    subprocess.check_output([runner,library,"64",str(4*len(pairs)),"1",
                                             src,dst,"4","1"])
                    self.assertEqual(dst.read_bytes(),expected)


if __name__ == "__main__":
    unittest.main()
