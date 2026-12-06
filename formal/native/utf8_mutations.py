"""Exercise the UTF-8 checker against independent mutations of linked image bytes."""
import argparse
import json
from pathlib import Path
import struct
import tempfile

from macho import Image
from utf8 import run, VerificationError


def test(artifact, core_file, *, release=False):
    img = Image(artifact)
    core = json.loads(core_file.read_bytes())
    run(img,core,release=release)
    entries = img.core_entries(core)
    ids = {(f["name"]["module"],f["name"]["name"]):i for i,f in enumerate(core["fns"])}
    start = entries[ids["simdutf8","valid_utf8"]][0]
    words = entries[ids["simdutf8","utf8_words"]][0]
    wrapper = entries[ids["payload","valid_utf8"]][0]
    cases = [
        ("span validation", start+0x24, 1),
        ("empty span return register", start+0x30, 1 << 5),
        ("invalid span return register", start+0x38, 1 << 5),
        ("ASCII load offset", start+0x84, 1<<15),
        ("ASCII maximum lane", start+0x90, 1<<5),
        ("table address", start+0xdc, 1<<10),
        ("predecessor lane", start+0x10c, 1<<11),
        ("nibble shift", start+0x118, 1<<16),
        ("classifier table operand",start+0x11c,1<<5),
        ("UTF-8 range threshold",start+0xf4,1<<5),
        ("errors accumulator",start+0x14c,1<<5),
        ("vector loop backedge",start+0x158,1<<5),
        ("tail importer",start+0x178,1),
        ("partial-vector spill offset",start+0x170,1<<15),
        ("end sentinel mask",start+0x1e8,1<<10),
        ("final vector zero comparison",start+0x1ec,1<<12),
        ("scalar rejection return register",start+0x418,1<<5),
        ("scalar minimum leading byte",start+0x37c,1<<10),
        ("truncated scalar",start+0x398,1),
        ("surrogate boundary",start+0x3b8,1<<10),
        ("four-byte upper bound",start+0x3e0,1<<10),
        ("continuation threshold",start+0x3f8,1<<10),
        ("word scanner copy address",words+0x24c,1<<10),
        ("word scanner branch relocation",words+0x18c,1<<5),
        ("wrapper callee",wrapper+24,1),
    ]
    text=img.text
    with tempfile.TemporaryDirectory(prefix="utf8-object-mutation-") as work:
        path=Path(work)/"changed.dylib"
        for label, address, mask in cases:
            if release:
                if words <= address < words+len(entries[ids["simdutf8","utf8_words"]][1]):
                    address += 0x164
                elif start+0x6c <= address < start+0x1fc:
                    address += 0x16c
                elif start+0x360 <= address < start+0x428:
                    address += 8
            off=text.offset + address-text.addr
            data=bytearray(img.data)
            word,=struct.unpack_from("<I",data,off)
            struct.pack_into("<I",data,off,word^mask)
            path.write_bytes(data)
            try:
                run(Image(path),core,release=release)
            except (VerificationError,KeyError):
                print("Rejected",label,flush=True)
            else:
                raise AssertionError(f"accepted {label} mutation")
    return len(cases)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact",type=Path)
    parser.add_argument("core",type=Path)
    parser.add_argument("--release", action="store_true")
    args=parser.parse_args()
    print(f"{test(args.artifact,args.core,release=args.release)} mutations rejected.")
