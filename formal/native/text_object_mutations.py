"""Alter the linked Text constructor and assignment and require the proof to fail."""
import argparse
import json
from pathlib import Path
import struct
import tempfile

from crc16 import VerificationError
from flow import linkage
from macho import Image
from text_object import assign, constructor
from utf8 import Routine


def check(path,core):
    img=Image(path)
    ids={(f["name"]["module"],f["name"]["name"]):i for i,f in enumerate(core["fns"])}
    entries=img.core_entries(core)
    def at(m,f): return entries[ids[m,f]][0]
    empty,assignment=at("text","empty"),at("text","assign")
    cases=[
        ("stack reservation",empty+0x24,1<<10),("zero-vector destination",empty+0x58,1<<10),
        ("initializer stride",empty+0x68,1<<10),("initializer backedge",empty+0x6c,1<<5),
        ("last partial store",empty+0x90,1<<10),("memcpy destination",empty+0x9c,1),
        ("length zeroing",empty+0xa4,1<<12),("guard load",empty+0xb0,1<<10),
        ("capacity",assignment+0x1c,1<<16),("input validation call",assignment+0x48,1),
        ("failure branch",assignment+0x4c,1<<5),("output slice length",assignment+0x50,1<<5),
        ("copy target",assignment+0x68,1),("used field address",assignment+0x6c,1<<5),
        ("success return",assignment+0x74,1<<5),("frame restoration",assignment+0x80,1<<10),
    ]
    with tempfile.TemporaryDirectory(prefix="text-object-mut-") as tmp:
        target=Path(tmp)/"changed.dylib"
        for label,addr,flip in cases:
            off=img.text.offset+addr-img.text.addr
            data=bytearray(img.data)
            struct.pack_into("<I",data,off,struct.unpack_from("<I",data,off)[0]^flip)
            target.write_bytes(data)
            cur=Image(target)
            entries2=cur.core_entries(core)
            imports,probes=linkage(cur)
            try:
                constructor(Routine(*entries2[ids["text","empty"]]),cur,imports,probes,{})
                assign(Routine(*entries2[ids["text","assign"]]),at("simdutf8","valid_utf8"),
                       at("text","copy"),{})
            except VerificationError:
                print("Rejected",label)
            else:
                raise AssertionError(f"accepted {label} mutation")
    return len(cases)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("artifact",type=Path)
    p.add_argument("core",type=Path)
    args=p.parse_args()
    print(f"{check(args.artifact,json.loads(args.core.read_bytes()))} mutations rejected.")
