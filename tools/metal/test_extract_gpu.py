"""Run Makoto's live-value schedules on both elements and a partial group."""
import os
from pathlib import Path
from random import Random
import struct
import subprocess
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import autotune, schedule_pgo, test_paired_extract as fixtures
else:
    import autotune
    import schedule_pgo
    import test_paired_extract as fixtures


@unittest.skipUnless(os.getenv("MAKOTOC_METAL"), "set MAKOTOC_METAL for GPU tests")
class ExtractGPU(unittest.TestCase):
    def test_scheduled_output(self):
        module = fixtures.mixed().replace("ulong a, ulong b)", "ulong a, ulong b, device ulong *out)")
        module = module.replace(fixtures.example.TAIL, """    out[0] = v10[0];
    out[1] = v11[1];
    return 0;
}
""")
        source = "#include <metal_stdlib>\nusing namespace metal;\n" + module + """
kernel void mk_map(device const ulong *inputs [[buffer(0)]],
                   device ulong *outputs [[buffer(1)]],
                   constant uint &count [[buffer(2)]],
                   uint i [[thread_position_in_grid]]) {
    if (4*i >= count) return;
    mk_entry(inputs[2*i], inputs[2*i+1], outputs+2*i);
}
"""
        edges = (0, 1, 2**32-1, 2**32, 2**63, 2**64-1)
        pairs = [(x,y) for x in edges for y in edges]
        rng = Random(55)
        pairs.extend((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(257))
        # Two successive right rotations by 16 and 8 compose to 24 bits.
        ref = fixtures.example.reference
        expected = b"".join(struct.pack("<QQ", ref((x>>1)|((x&1)<<63),y,24)[0],
                                       ref(y,x,24)[1]) for x,y in pairs)
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            runner = autotune.runner(folder)
            src = folder/"inputs.bin"
            src.write_bytes(b"".join(struct.pack("<QQ",x,y) for x,y in pairs))
            programs = dict(schedule_pgo.variants(source))
            for tag in ("default","vector","left","right","reuse_left","reuse_right_all",
                        "left_earlier8_all","right_later16"):
                with self.subTest(tag=tag):
                    library = autotune.compile_library(programs[tag],folder/tag)
                    dst = folder/(tag+".bin")
                    subprocess.check_output([runner,library,"64",str(4*len(pairs)),"1",
                                             src,dst,"4","1"])
                    self.assertEqual(dst.read_bytes(),expected)


if __name__=="__main__":
    unittest.main()
