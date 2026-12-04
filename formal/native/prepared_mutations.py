"""Require incorrect encoder alignment, length-width and capacity checks to fail."""

import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from macho import Image, require
from prepared import run


def check(source, core):
    img = Image(source)
    addr, code = img.symbol("_makoto_encode_prepared")
    off = img.text.offset + addr - img.text.addr
    cases = [
        (19, 0xF100249F, 0xF100209F, "alignment 8 gets the wrong header size"),
        (38, 0xF102027F, 0xF102067F, "length 128 gets a one-byte prefix"),
        (50, 0x54000543, 0x54000549, "reject an exactly fitting empty frame"),
    ]
    for index, current, wrong, reason in cases:
        require(struct.unpack_from("<I", code, 4 * index)[0] == current, "unexpected guard instruction")
        with tempfile.TemporaryDirectory(prefix="norito-guard-control-") as directory:
            out = Path(directory)
            patched = bytearray(img.data)
            struct.pack_into("<I", patched, off + 4 * index, wrong)
            file = out / "candidate"
            file.write_bytes(patched)
            try:
                run(file, core, out)
            except subprocess.CalledProcessError:
                print("Rejected", reason, flush=True)
            else:
                raise ValueError("accepted mutation: " + reason)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    a = p.parse_args()
    check(a.image, a.core)
