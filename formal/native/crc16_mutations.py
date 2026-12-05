"""Negative controls for the normal-return proof of the two linked CRC functions."""
import argparse
import json
from pathlib import Path
import struct
import tempfile

from crc16 import VerificationError, run
from macho import Image


def test(artifact, core_file, *, release=False):
    image = Image(artifact)
    core = json.loads(core_file.read_bytes())
    run(image, core, release=release)
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"]) if f["name"]["module"] == "literal"}
    entries = image.core_entries(core)
    start = entries[ids["prefix_crc"]][0]
    wrapper = entries[ids["checksum"]][0]
    table = image.address("_mk_ccitt_table")
    text = image.text
    with tempfile.TemporaryDirectory(prefix="crc16-object-mutation-") as work:
        target = Path(work)/"changed.dylib"
        def check(label, address, mask):
            offset = text.offset + address - text.addr
            contents = bytearray(image.data)
            word, = struct.unpack_from("<I", contents, offset)
            struct.pack_into("<I", contents, offset, word ^ mask)
            target.write_bytes(contents)
            try:
                run(Image(target),core,release=release)
            except VerificationError:
                print("Rejected",label)
            else:
                raise AssertionError("accepted mutation: " + label)
        cases = [
            ("weaken end/len comparison", start+0x10, 2),
            ("wrong hardware threshold", start+0x18, 1 << 10),
            ("incorrect seed", start+0x2c, 1 << 10),
            ("wrong hardware multiplier", start+0x3c, 1 << 5),
            ("load from the wrong pointer", start+0x4c, 1 << 5),
            ("fold the wrong lane", start+0x58, 1 << 30),
            ("wrong reflected wire order", start+0x54, 1 << 11),
            ("short hardware loop", start+0x68, 1 << 10),
            ("wrong long-loop back edge", start+0x70, 1 << 5),
            ("extract the wrong byte", start+0x80, 1 << 17),
            ("incorrect table relocation", start+0x88, 1 << 10),
            ("corrupted table entry", table+108, 1),
            ("clobber a callee-saved register", start+0x84, 1 << 4),
            ("short four-byte read", start+0x1c4, 1 << 10),
            ("read past byte boundary", start+0x270, 1 << 12),
            ("skip tail for nonzero remaining", start+0x264, 1 << 24),
            ("return a different register", start+0x28c, 1 << 5),
            ("restore LR from wrong stack slot", start+0x290, 1 << 15),
            ("wrong wrapper call destination", wrapper+28, 1),
            ("clobber caller stack on wrapper return", wrapper+36, 1 << 10),
        ]
        if release:
            # The leaf moves its valid-span polynomial path past the fallback
            # and returns directly. Mutate actual release addresses and registers.
            cases = [(label,addr + (0xc4 if start+0x20<=addr<start+0x290 else 0),mask)
                     for label,addr,mask in cases[2:-3] if label != "clobber a callee-saved register"]
            cases += [("span selection",start+8,1),("hardware threshold",start+0xdc,1<<10),
                      ("return register",start+0x354,1<<5),("wrapper length",wrapper,1<<10),
                      ("wrapper tail target",wrapper+4,1)]
        for row in cases:
            check(*row)
        # Change one CRC basis image *and its entire linear span*. This table
        # passes the linearity gate; the all-input transition must reject it.
        contents = bytearray(image.data)
        offset = text.offset + table - text.addr
        for i in range(256):
            if i & 1:
                contents[offset+2*i] ^= 1
        target.write_bytes(contents)
        try:
            run(Image(target),core,release=release)
        except VerificationError as e:
            if "reduction" not in str(e) and "transition" not in str(e):
                raise
            print("Rejected linear but incorrect table")
        else:
            raise AssertionError("accepted changed table basis")
    return len(cases)+1


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("artifact",type=Path)
    p.add_argument("core",type=Path)
    p.add_argument("--release",action="store_true")
    args=p.parse_args()
    print(f"{test(args.artifact,args.core,release=args.release)} mutations rejected.")
