"""Change checked diagnostics and their guards in private ARM64 library copies."""

import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from verify import Image, addr_page, require, words

HERE = Path(__file__).resolve().parent


def check(imagefile, core, ofuda):
    image = Image(imagefile)
    rotate, code = image.symbol("_mk_fn11")
    high, zero = rotate + 56, rotate + 96
    require(len(code) == 136, "changed rotate routine")
    first = words(image.read(high, 40))
    text = addr_page(high + 12, first[3]) + ((first[4] >> 10) & 4095)
    with tempfile.TemporaryDirectory(prefix="norito-diagnostic-controls-") as temp:
        work = Path(temp)
        candidate = work / "candidate.dylib"

        def refuse(label, pc, new, expected):
            mutant = bytearray(image.data)
            offset = image.text.offset + pc - image.text.addr
            mutant[offset : offset + len(new)] = new
            candidate.write_bytes(mutant)
            out = work / label
            result = subprocess.run(
                [
                    sys.executable,
                    HERE / "verify.py",
                    "--image",
                    candidate,
                    "--core",
                    core,
                    "--ofuda",
                    ofuda,
                    "--out",
                    out,
                ],
                capture_output=True,
                text=True,
            )
            require(
                result.returncode != 0
                and not (out / "diagnostics.json").exists()
                and expected in (result.stdout + result.stderr),
                f"{label}: unexpected verdict {result.stdout[-500:]} {result.stderr[-500:]}",
            )
            print("Rejected", label, flush=True)

        def encoded(n):
            return struct.pack("<I", n)

        refuse(
            "wrong-source-span",
            text + len("sha2::rotate_right#s0.shift.1 src/sha2.mkt:"),
            b"9",
            "differs from every certified Core record",
        )
        refuse("wrong-status", high + 32, encoded(first[8] ^ (1 << 5)), "decode " + str(high))
        refuse("wrong-stream", high + 4, encoded(first[1] + (1 << 10)), "decode " + str(high))
        # Both branch targets print valid source diagnostics. This still reverses
        # which Makoto shift failed, including for a zero rotation count.
        branch_pc = rotate + 12
        branch = words(image.read(branch_pc, 4))[0]
        mask = (2**19 - 1) << 5

        def into(dest):
            return encoded((branch & ~mask) | (((dest - branch_pc) // 4) << 5))

        refuse("wrong-fault-site", branch_pc, into(zero), "guards " + str(rotate))
        refuse("interior-branch", branch_pc, into(high + 4), "enters a partial diagnostic")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "ofuda"):
        p.add_argument("--" + key, type=Path, required=True)
    a = p.parse_args()
    check(a.image, a.core, a.ofuda)
