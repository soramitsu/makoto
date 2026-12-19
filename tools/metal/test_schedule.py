"""Exercise independent updates and interleaved helper calls on Metal."""
import os
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile
import unittest

if __package__:
    from . import pgo
else:
    import pgo


SOURCE = """
fn brighten(row: &mut [u32; 4], offsets: &[u32; 4]) {
    let mut i: usize = 0;
    while i < 4 invariant i <= 4 decreases 4 - i {
        row[i] = row[i] +% offsets[i];
        row[i] = row[i] *% 3;
        i += 1;
    }
}
pub fn sample(x: u32) -> u32 {
    let offsets: [u32; 4] = [1, 2, 3, 4];
    let mut a: [u32; 4] = [x; 4];
    let mut b: [u32; 4] = [x +% 2; 4];
    let mut c: [u32; 4] = [x +% 4; 4];
    let mut d: [u32; 4] = [x +% 6; 4];
    brighten(&mut a, &offsets);
    brighten(&mut b, &offsets);
    brighten(&mut c, &offsets);
    brighten(&mut d, &offsets);
    let value: u32 = a[0] +% b[1] +% c[2] +% d[3];
    if value > 0x7fffffffu32 { 0x7fffffffu32 } else { value }
}
"""
SPEC = """
pub fn sample(x: u32) -> u32 ensures result <= 0x7fffffffu32;
example sample(0) == 66;
example sample(1) == 78;
example sample(0) != 0x80000000u32;
"""


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for GPU tests")
class ScheduledArithmetic(unittest.TestCase):
    def test_all_schedules_against_independent_modular_reference(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            package = pgo.a.HERE.parents[1] / "examples/metal-map"
            (root/"Kamotsu.toml").write_bytes((package/"Kamotsu.toml").read_bytes())
            (root/"src").mkdir()
            (root/"src/pixels.mkt").write_text(SOURCE)
            (root/"src/pixels.spec.mkt").write_text(SPEC)
            compiler = os.environ["MAKOTOC_METAL"]
            bundle = pgo.emit(compiler, root, "pixels::sample", schedule_arithmetic=True)
            variants = [v for v in bundle["variants"] if v["items_per_thread"] == 2]
            self.assertEqual({v["policy"] for v in variants},
                             {"default", "interleave2", "interleave4", "calls2", "calls4"})
            self.assertEqual(len({v["ops"] for v in variants}), 1)
            runner = pgo.a.runner(root)
            rng = Random(48)
            xs = [0, 1, 0xffffffff] + [rng.getrandbits(32) for _ in range(254)]
            src, dst = root/"in.bin", root/"out.bin"
            src.write_bytes(b"".join(struct.pack("<I", x) for x in xs))
            expected = b"".join(struct.pack("<I", min(0x7fffffff, (12*x+66) & 0xffffffff)) for x in xs)
            for v in variants:
                with self.subTest(policy=v["policy"]):
                    lib = pgo.a.compile_library(v["source"], root/pgo.tag(v))
                    subprocess.check_output([runner, lib, "64", str(len(xs)), "1", src, dst, "2", "1"])
                    self.assertEqual(dst.read_bytes(), expected)

