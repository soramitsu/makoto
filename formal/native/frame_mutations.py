"""Check that valid A64 mutations to the measured frame encoder break its proof."""

import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from macho import Image, require
from prepared_frame import FORMAL, FramePath, verify_case
from release.prevalidated import ReleaseFrame


def check(source, *, release=False):
    original = Image(source)
    cadical = subprocess.check_output(["lake", "env", "which", "cadical"], cwd=FORMAL, text=True).strip()
    callee = "_mk_pending_read_29_1"
    cases = [
        (callee, 111, 0x528009C8, 0x528009E8, "wire magic"),
        (callee, 192, 0x52800048, 0x52800068, "compact layout flag"),
        (callee, 78, 0x92800000, 0x92800020, "checksum seed"),
        ("_mk_fn40", 5, 0x39000103, 0x39000503, "little-endian word destination"),
    ]
    if release:
        traced = ReleaseFrame(original, 300, 2, False)
        traced.finish()
        names = {name for name, _ in traced.seen}
        callee, = [name for name in names if name.startswith("_mk_pending_read_")]
        word_writer, = [name for name in names if name.startswith("_mk_fn")]
        cases = [(callee,113,0x528009c8,0x528009e8,"wire magic"),
                 (callee,81,0x92800000,0x92800020,"checksum seed"),
                 (word_writer,4,0xf8226803,0xf8226801,"word store data"),
                 ("_makoto_encode_prepared",64,0x3219014b,0x3218014b,"prefix continuation bit")]
    for name, index, old, new, label in cases:
        address, code = original.symbol(name)
        require(struct.unpack_from("<I", code, 4 * index)[0] == old, "mutation anchor changed")
        raw = bytearray(original.data)
        offset = original.text.offset + address - original.text.addr + 4 * index
        struct.pack_into("<I", raw, offset, new)
        with tempfile.TemporaryDirectory(prefix="norito-frame-control-") as directory:
            out = Path(directory)
            candidate = out / "candidate"
            candidate.write_bytes(raw)
            try:
                case = ("medium",300,2,False,None) if release else ("small",23,1,False,None)
                verify_case(Image(candidate),out,cadical,case,path_type=ReleaseFrame if release else FramePath)
            except (subprocess.CalledProcessError, ValueError):
                print("Rejected", label, flush=True)
            else:
                raise AssertionError("accepted changed " + label)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("--release",action="store_true")
    args = parser.parse_args()
    check(args.image,release=args.release)
