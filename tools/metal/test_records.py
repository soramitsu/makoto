"""Exercise the optional Metal record sink with a small image producer."""
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import unittest

if __package__:
    from . import autotune as a
else:
    import autotune as a


# Each invocation owns 16 output words. The last two trace the first RGB
# value offered to each reservation and its call order, even when skipped.
KERNEL = r"""
struct PixelSink {
    device uint *dst;
    uint skip;
    uint calls;

    device uint *reserve(thread const uint *record, uint which) thread {
        if (which >= 2u) return nullptr;
        dst[14 + which] = (++calls << 24) | (record[0] & 0xffffffu);
        if (skip & (1u << which)) return nullptr;
        return dst + 7 * which;
    }
};

kernel void mk_map(device const uint *input [[buffer(0)]],
                   device uint *output [[buffer(1)]],
                   constant uint &count [[buffer(2)]],
                   uint gid [[thread_position_in_grid]]) {
    if (gid >= count / 16u) return;
    device const uint *src = input + 16u * gid;
    device uint *dst = output + 16u * gid;
    for (uint i = 0; i < 16; ++i) dst[i] = src[15];
    uint words[14];
    for (uint i = 0; i < 14; ++i) {
        const uint p = src[i];
        uchar rgb[3] = {uchar(p >> 16), uchar(p >> 8), uchar(p)};
        words[i] = mk_entry(rgb);
    }
    PixelSink sink = {dst, src[14], 0u};
    mk_store_records(words, sink);
}
"""


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for Metal integration")
class MetalRecords(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        package = a.HERE.parents[1] / "examples/metal-map"
        shutil.copyfile(package / "Kamotsu.toml", self.root / "Kamotsu.toml")
        shutil.copytree(package / "src", self.root / "src")
        self.cmd = [os.environ["MAKOTOC_METAL"], "emit-metal", "--release",
                    "--device-function", "--library-json", "--item", "pixels::opaque"]

    def emit(self, *args):
        return json.loads(subprocess.check_output([*self.cmd, *args, self.root]))

    def test_shape_is_opt_in_and_changes_the_profile(self):
        self.assertNotIn("mk_store_records", self.emit()["source"])
        plain = self.emit("--profile-generate")
        records = self.emit("--profile-generate", "--record-sink", "2x7")
        self.assertEqual(plain["core"], records["core"])
        self.assertNotEqual(plain["set"], records["set"])
        self.assertTrue(all("mk_store_records" not in v["source"] for v in plain["variants"]))
        self.assertTrue(records["variants"])
        self.assertTrue(all("mk_store_records" in v["source"] for v in records["variants"]))
        for shape in ("0x7", "2x0", "2", "2x7x1", "5x13", "18446744073709551615x2"):
            with self.subTest(shape=shape):
                result = subprocess.run([*self.cmd, "--record-sink", shape, self.root],
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("--record-sink", result.stderr)
                self.assertNotIn("mk_entry", result.stdout)

    def test_reserve_each_record_once_and_skip_independently(self):
        module = self.emit("--record-sink", "2x7")
        self.assertIn("mk_store_records", module["source"])
        source = "#include <metal_stdlib>\nusing namespace metal;\n" + module["source"] + KERNEL
        library = a.compile_library(source, self.root / "records")
        src, dst = self.root / "in.bin", self.root / "out.bin"
        batch = struct.Struct("<16I")
        inputs, expected = [], []
        for skip in range(4):
            pixels = [(0x123456 + 0x30107*i + 0x28130f*skip) & 0xffffff for i in range(14)]
            sentinel = 0xdead0000 + skip
            inputs.append(batch.pack(*pixels, skip, sentinel))
            output = [sentinel if skip & (1 << (i//7)) else 0xff000000 | p
                      for i, p in enumerate(pixels)]
            expected.append(batch.pack(*output, 0x01000000 | pixels[0], 0x02000000 | pixels[7]))
        src.write_bytes(b"".join(inputs))
        subprocess.check_output([a.runner(self.root), library, "64", str(len(inputs)*16),
                                 "1", src, dst, "1", "1"])
        self.assertEqual(list(batch.iter_unpack(dst.read_bytes())), [batch.unpack(x) for x in expected])


if __name__ == "__main__":
    unittest.main()
