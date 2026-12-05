"""Reject release writer calls with altered buffer loans, cursor or scalar arguments."""
import argparse
import json
from pathlib import Path
import struct
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from macho import Image, require
from release.forward_domains import Handoffs


def check(imagefile, corefile):
    im=Image(imagefile)
    core=json.loads(corefile.read_bytes())
    checker=Handoffs(im,core)
    rows=checker.scan()
    controls=[
        ("encoder::write_field","payload::put_span",-12,0x910043e0,0x910003e0,"changed borrowed"),
        ("payload::put_tagged","payload::put_span",-8,0x91000421,0x91000821,"unsafe tagged cursor advance"),
        ("encoder::write_string","simdutf8::valid_utf8",-4,0xd2800001,0xd2800021,"unchecked string input subspan"),
        ("encoder::write_text","text::write",-20,0xaa0203e3,0xaa0103e3,"changed Text object loan"),
        ("encoder::seal","frame::seal_frame",-4,0x910003e1,0x910043e1,"changed borrowed"),
    ]
    results=[]
    with tempfile.TemporaryDirectory() as tmp:
        for caller,callee,offset,before,after,expected in controls:
            site=next(r for r in rows if r["caller"]==caller and r["callee"]==callee)
            pc=site["pc"] + offset
            loc=im.text.offset+pc-im.text.addr
            image=bytearray(im.data)
            require(struct.unpack_from("<I",image,loc)[0]==before, "wrong negative control word")
            struct.pack_into("<I",image,loc,after)
            path=Path(tmp)/"changed.dylib"
            path.write_bytes(image)
            try:
                Handoffs(Image(path),core).scan()
            except ValueError as error:
                require(expected in str(error),"unrelated negative control rejection: "+str(error))
            else:
                raise ValueError(f"accepted forward-domain mutation at {pc:#x}")
            results.append(dict(caller=caller,callee=callee,pc=pc,reason=expected))
    return results


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("image",type=Path)
    p.add_argument("core",type=Path)
    a=p.parse_args()
    print(json.dumps(check(a.image,a.core),indent=2))
