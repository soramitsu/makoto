"""Mutate native call arguments, borrowed object fields and boundary decisions."""
import argparse
from itertools import product
import json
from pathlib import Path
import struct
import tempfile

from arrays import ArrayCaller, read_paths, write_paths
from collection_calls import State
from field_marks import Marker, patch, reservation
from encoder_calls import trace as encoder_trace
from flow import linkage
from macho import Image
from span_calls import Caller, put_span
from tagged_read import Tagged
from utf8 import Routine


def check(path,core):
    img=Image(path)
    ids={(f["name"]["module"],f["name"]["name"]):i for i,f in enumerate(core["fns"])}
    cases=[
        ("encoder","write_text",0x18,1<<10,"failed flag offset"),
        ("encoder","write_text",0x40,1<<10,"layout load"),
        ("encoder","write_text",0x48,1,"text call target"),
        ("encoder","advance",0x34,1<<10,"layout required to mark"),
        ("encoder","write_bool",0x2c,1,"bool destination comparison"),
        ("encoder","write_bool",0x40,1<<10,"new cursor"),
        ("encoder","write_signed",0x40,1,"signed payload call"),
        ("collections","open_entries",0x6c,1<<16,"minimum entry stride"),
        ("collections","open_sequence",0x58,1<<10,"minimum sequence width"),
        ("collections","open_map",0x58,1<<5,"map length shift"),
        ("collections","open_map",0xc0,1,"returned map flag"),
        ("collections","open_entries",0x74,2,"count comparison"),
        ("collections","next_element",0x10,1<<10,"iterator map flag"),
        ("collections","next_element",0x88,1<<12,"last element boundary"),
        ("collections","next_element",0xb8,1<<10,"cursor destination"),
        ("collections","next_entry",0x80,1,"value span call"),
        ("collections","next_entry",0x10c,1<<10,"returned key"),
        ("payload","get_span",0x44,1,"field length bounds"),
        ("payload","get_span",0x74,1<<16,"field end addition"),
        ("payload","get_tagged",0x18,1,"before reading tag"),
        ("payload","get_tagged",0x2c,1<<16,"tag byte index"),
        ("payload","read_result",0x7c,1<<16,"failure masking"),
        ("payload","read_option",0xd4,1<<5,"absent empty span"),
        ("payload","put_span",0x38,1<<16,"prefix width shift"),
        ("payload","put_span",0x74,1<<16,"second capacity check"),
        ("payload","put_span",0xc4,1<<12,"copy overlap predicate"),
        ("payload","put_span",0x150,1,"libc memcpy target"),
        ("payload","put_span",0x1cc,1<<16,"final cursor addition"),
        ("payload","write_field",0x18,1<<10,"field layout"),
        ("payload","write_bytes",0x28,1,"span callee"),
        ("payload","write_string",0x30,1,"UTF-8 validator target"),
        ("payload","read_string",0x48,1<<5,"validated start"),
        ("payload","write_option",0x9c,1<<10,"absent cursor return"),
        ("payload","put_tagged",0x4c,1,"tagged span target"),
        ("encoder","write_result",0x84,1,"error tag store"),
        ("encoder","write_option",0x8c,1<<10,"writer compact marker"),
        ("encoder","write_field",0x4c,1,"wrong field writer"),
        ("encoder","write_bytes",0x4c,1,"wrong byte writer"),
        ("encoder","write_string",0x48,1,"unchecked text validation"),
        ("encoder","write_string",0x64,1,"wrong validated-span producer"),
        ("payload","begin_field",0x28,1<<16,"reserved byte count"),
        ("encoder","begin_field",0x54,1<<10,"new open field destination"),
        ("payload","finish_field",0xa8,1<<16,"widened prefix shift"),
        ("payload","finish_field",0x158,1,"overlapping field move"),
        ("encoder","finish_field",0x5c,1,"backpatch target"),
        ("encoder","seal",0x64,1,"frame sealing target"),
        ("payload","write_array",0x40,1<<16,"capacity division stride"),
        ("payload","write_array",0x100,1<<5,"array header store address"),
        ("payload","read_array",0x0c,1<<5,"input bounds"),
        ("encoder","write_array",0x4c,1,"array writer target"),
    ]
    original=img.core_entries(core)
    def address(mod,name):
        return original[ids[mod,name]][0]
    get=address("payload","get_span")
    prefix=address("payload","get_prefix")
    put=address("payload","put_span")
    targets={"put":put,"get":get,"utf":address("simdutf8","valid_utf8")}
    enc_targets={"write_signed":address("payload","write_signed"),"write_text":address("text","write")}
    imports,_=linkage(img)
    with tempfile.TemporaryDirectory(prefix="norito-caller-mut-") as temporary:
        changed_path=Path(temporary)/"candidate.dylib"
        for mod,name,off,mask,label in cases:
            data=bytearray(img.data)
            raw=img.text.offset+address(mod,name)-img.text.addr+off
            struct.pack_into("<I",data,raw,struct.unpack_from("<I",data,raw)[0]^mask)
            changed_path.write_bytes(data)
            changed=Image(changed_path)
            r=Routine(*changed.core_entries(core)[ids[mod,name]])
            try:
                if name=="begin_field":
                    reservation(r,mod=="encoder")
                elif name=="finish_field" and mod=="payload":
                    patch(r,address("payload","put_prefix"),imports)
                elif name in ("finish_field","seal"):
                    target=address("payload","finish_field") if name=="finish_field" else address("frame","seal_frame")
                    for args in product(range(3),range(2),range(2),range(2),range(2)):
                        state=Marker(name,*args)
                        state.exec(r,target)
                        state.verify()
                elif name=="write_array" and mod=="payload":
                    write_paths(r)
                elif name=="read_array":
                    read_paths(r)
                elif name=="write_array":
                    for layout,empty,ok,failed,mark in product(range(3),range(2),range(2),range(2),range(2)):
                        state=ArrayCaller("encoder","write_array",layout,0,0,empty,ok,0,failed,mark)
                        state.exec(r,address("payload","write_array"))
                        state.verify()
                elif mod=="encoder" and name not in ("write_option","write_result","write_bytes","write_field","write_string"):
                    for args in product(range(3),range(2),range(2),range(2),range(2)):
                        encoder_trace(r,name,enc_targets.get(name),*args)
                elif mod=="collections" or name=="get_span":
                    next_=name.startswith("next_")
                    maps=(0,) if name=="open_sequence" else (1,) if name=="open_map" else (0,1)
                    for args in product(range(3),maps,(0,1),(0,1),(-1,0,1),(0,1),(0,1),(0,1,2)):
                        s=State(name,*args)
                        s.exec(r,get if next_ else prefix)
                        s.verify()
                elif name in ("get_tagged","read_option","read_result"):
                    opts=(0,1) if name=="get_tagged" else (int(name=="read_option"),)
                    for args in product(range(3),opts,(-1,0,1),(-1,0,1),(0,1,2,255),(0,1)):
                        s=Tagged(name,*args)
                        s.exec(r,get)
                        s.verify()
                elif name=="put_span":
                    put_span(r,address("payload","put_prefix"),imports)
                else:
                    for args in product(range(3),(0,1),(-1,0,1),(0,1),(0,1),(0,1),(0,1),(0,1)):
                        s=Caller(mod,name,*args)
                        s.exec(r,targets)
                        s.verify()
            except (ValueError,KeyError):
                print("Rejected",name,label)
            else:
                raise AssertionError(f"accepted {name} {label}")
    return len(cases)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("artifact",type=Path)
    p.add_argument("core",type=Path)
    args=p.parse_args()
    print(f"{check(args.artifact,json.loads(args.core.read_bytes()))} mutations rejected.")
