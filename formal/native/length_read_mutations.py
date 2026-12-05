"""Exercise the linked decoder's rejection of altered bounds, values, ABI and edges."""
import argparse
import json
from pathlib import Path
import struct
import tempfile

from length_read import get_prefix, wrapper
from macho import Image
from utf8 import Routine


def check(path, core):
    img = Image(path)
    entries = img.core_entries(core)
    ids = {f["name"]["name"]:i for i,f in enumerate(core["fns"]) if f["name"]["module"]=="payload"}
    decoder = entries[ids["get_prefix"]][0]
    count = entries[ids["read_count"]][0]
    fixed = entries[ids["read_word"]][0]
    cases = [
        ("invalid span", decoder+0x1c, 1),
        ("empty span", decoder+0x30, 1),
        ("first input address", decoder+0x38, 1<<16),
        ("wrong terminator bit", decoder+0x44, 1<<19),
        ("wrong option tag", decoder+0x50, 1<<5),
        ("incorrect result payload", decoder+0x58, 1<<10),
        ("fixed-layout width", decoder+0x6c, 1<<5),
        ("fixed-layout callee", decoder+0x70, 1),
        ("truncation", decoder+0x84, 1),
        ("second digit shift", decoder+0x8c, 1<<16),
        ("second digit mask", decoder+0x8c, 1<<10),
        ("overlong canonicality", decoder+0x9c, 1<<24),
        ("invalid-length cursor", decoder+0xb4, 1<<10),
        ("reset output", decoder+0xd0, 1<<10),
        ("ninth digit shift", decoder+0x160, 1<<16),
        ("overflow at tenth digit", decoder+0x178, 1<<10),
        ("top bit of u64", decoder+0x180, 1<<16),
        ("tenth digit cursor", decoder+0x184, 1<<10),
        ("count layout discriminant",count+0x14,1<<10),
        ("count target",count+0x20,1),
    ]
    with tempfile.TemporaryDirectory(prefix="length-read-mut-") as work:
        target = Path(work)/"mut.dylib"
        for label,address,mask in cases:
            data = bytearray(img.data)
            off = img.text.offset + address - img.text.addr
            struct.pack_into("<I",data,off,struct.unpack_from("<I",data,off)[0]^mask)
            target.write_bytes(data)
            changed = Image(target).core_entries(core)
            try:
                get_prefix(Routine(*changed[ids["get_prefix"]]),fixed)
                wrapper(Routine(*changed[ids["read_count"]]),decoder,True)
            except (ValueError,KeyError):
                print("Rejected",label)
            else:
                raise AssertionError("accepted mutation: "+label)
    return len(cases)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("artifact",type=Path)
    p.add_argument("core",type=Path)
    args=p.parse_args()
    print(f"{check(args.artifact,json.loads(args.core.read_bytes()))} mutations rejected.")
