"""Exercise incorrect arguments, overlap decisions and imported targets in the linked memory calls."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flow import linkage
from macho import Image, require
from release import container_bulk, fields, memory_domains
from utf8 import Routine
import text_copy


def check(imagefile,corefile):
    image=Image(imagefile)
    core=json.loads(corefile.read_bytes())
    ids={f["name"]["module"]+"::"+f["name"]["name"]:i for i,f in enumerate(core["fns"])}
    # The baseline load and exact original word prevent a stale test from checking a different instruction.
    cases=[
        ("payload::finish_field",0x188,0x94000bba,None,"invalid field move"),
        ("payload::copy_bytes",0x9c,0x94000a4a,None,"unexpected call"),
        ("payload::put_span",0x16c,0x54000322,0x54000323,"unexpected instruction"),
        ("text::write",0x21c,0xaa0303e1,0xaa0803e1,"unsolved goals"),
        ("sha2::clear_tail",0x14,0xcb010108,0xcb010508,"unexpected instruction"),
        ("sha512::finalize",0xd0,0x91000500,0x91000900,"incorrect SHA padding bzero span"),
    ]
    entries=image.core_entries(core)
    imports,_=linkage(image)
    reports=[]
    with tempfile.TemporaryDirectory() as work:
        tmp=Path(work)
        for caller,off,old,new,reason in cases:
            start,_=entries[ids[caller]]
            pc=start+off
            data=bytearray(image.data)
            loc=image.text.offset+pc-image.text.addr
            require(struct.unpack_from("<I",data,loc)[0]==old,f"negative control changed at {pc:#x}")
            if new is None:
                symbol="_memcpy" if caller=="payload::finish_field" else "_memmove"
                target=next(addr for addr,sym in imports.items() if sym==symbol)
                new=37*2**26+((target-pc)//4 %2**26)
            struct.pack_into("<I",data,loc,new)
            path=tmp/"mutation.dylib"
            path.write_bytes(data)
            mutant=Image(path)
            entry=mutant.core_entries(core)[ids[caller]]
            r=Routine(*entry)
            try:
                if caller.endswith("finish_field"):
                    fields.lift(r,imports)
                elif caller.endswith("copy_bytes"):
                    text_copy.trace(r.words,r.base,imports,True,True)
                elif caller.endswith("put_span"):
                    container_bulk.copy_tail(r,False,imports)
                elif caller=="text::write":
                    goal=memory_domains.bulk_path(r,True,True,0x224)
                    # This instruction still selects memcpy. Its source is now the output
                    # capacity, and the generated identity and readable-span obligations fail.
                    module=tmp/"IncorrectMemoryDomain.lean"
                    module.write_text(Path(memory_domains.__file__).with_name("memory_domains.lean.inc").read_text()+"\n"+goal+"\n")
                    proc=subprocess.run(["lean",module],cwd=text_copy.FORMAL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                    require(proc.returncode!=0 and "unsolved goals" in proc.stdout,"accepted altered memcpy argument")
                    raise ValueError("unsolved goals")
                elif caller.endswith("clear_tail"):
                    memory_domains.clear_tail(r,64,32)
                else:
                    compressor=entries[ids["sha512::compress"]][0]
                    memory_domains.finalizer(mutant,imports,entry,compressor,128,start+0xd8)
            except ValueError as e:
                require(reason in str(e),"unrelated mutation failure: "+str(e))
            else:
                raise ValueError("accepted memory mutation in "+caller)
            reports.append(dict(caller=caller,pc=pc,original=old,mutated=new,rejection=reason))
    return reports


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("image",type=Path)
    p.add_argument("core",type=Path)
    a=p.parse_args()
    print(json.dumps(check(a.image,a.core),indent=2))
