"""Check stateful encoder wrappers and their exact native call ABI.

All numeric arguments, buffers, cursor values and contents are symbolic. Only
finite discriminants are enumerated. Distinct Makoto mutable loans guarantee
that a payload write cannot alias its caller's Writer or private frame.
"""
import hashlib
from itertools import product
import json
from pathlib import Path
import struct
import subprocess
import os

from crc16 import signed, require
from utf8 import Routine

NAMES = ("advance","write_bool","write_length","write_count","write_text","write_signed")
HERE = Path(__file__).resolve().parent


def trace(r, kind, target, layout, failed, compact, success, flag):
    advance = kind=="advance"
    is_bool = kind=="write_bool"
    x = {0:"writer",1:"desc",2:"value",3:"signed",31:0}
    if advance:
        x.update({1:success,2:"next",3:flag})
    if is_bool:
        x[2]=flag
    saved = {i:f"caller{i}" for i in (19,20,29,30)}
    x.update(saved)
    fields = {(0,4):layout,(16,8):"pos",(24,1):failed,(25,1):compact}
    stack = {}
    frame = 0
    vector = None
    called = False
    bool_byte = None
    pc = 0
    z = carry = None

    def condition(cc):
        require((cc in (0,1) and z is not None) or (cc in (2,3) and carry is not None),"invalid flags")
        return {0:z,1:not z,2:carry,3:not carry}[cc]

    for _ in range(72):
        w=r.get(pc)
        d,n,m=w&31,w>>5&31,w>>16&31
        if w==0xd100c3ff:
            require(frame==0,"nested frame")
            frame=48
        elif w==0x9100c3ff:
            require(frame==48,"wrong frame release")
            frame=0
            stack.clear()
        elif w in (0xa9014ff4,0xa9027bfd,0xa9414ff4,0xa9427bfd):
            require(frame==48,"spill outside frame")
            regs=(d,w>>10&31)
            slot=8*(w>>15&127)
            if w>>22&1:
                x[regs[0]],x[regs[1]]=stack.pop(slot)
            else:
                require(slot not in stack,"duplicate spill")
                stack[slot]=x[regs[0]],x[regs[1]]
        elif w==0x910083fd:
            require(frame==48,"FP outside frame")
            x[29]="privateFP"
        elif w==0x3dc00020:
            require(x[1]=="desc","not loading the output descriptor")
            vector="descriptor-copy"
        elif w==0x3d8003e0:
            require(frame==48 and vector=="descriptor-copy","invalid descriptor spill")
            stack[0]=vector
        elif w==0x910003e0:
            require(frame==48 and stack[0]=="descriptor-copy","invalid private descriptor")
            x[0]="private-desc"
        elif w&0xffe0ffe0==0xaa0003e0:
            x[d]=x[m]
        elif w&0xff800000==0x52800000:
            require(w>>21&3<2,"invalid MOVZ")
            x[d]=(w>>5&65535)<<(16*(w>>21&3))
        elif w&0xffc00000 in (0x39400000,0xb9400000,0xf9400000,0x39000000,0xf9000000):
            size=1<<(w>>30)
            field=((w>>10&4095)*size,size)
            if w>>22&1:
                if x[n]=="writer":
                    x[d]=fields[field]
                else:
                    require(x[n]=="desc" and field in ((0,8),(8,8)),"unmodeled load")
                    x[d]="data" if field==(0,8) else "limit"
            else:
                require(x[n]=="writer" and field in ((16,8),(24,1),(25,1)),"unmodeled effect")
                fields[field]=x[d]
        elif w & 0xff000000 in (0x34000000,0x35000000):
            require(isinstance(x[d],int),"unclassified CBZ input")
            if bool(x[d])==bool(w>>24&1):
                pc+=4*signed(w>>5&0x7ffff,19)
                continue
        elif w&0xffc0001f==0x7100001f:
            require(isinstance(x[n],int),"unclassified CMP input")
            imm=w>>10&4095
            z=x[n]==imm
            carry=x[n]>=imm
        elif w&0xfffffc1f==0xf2401c1f:
            require(isinstance(x[n],int),"unclassified option tag")
            z=(x[n]&255)==0
            carry=False
        elif w==0xeb09011f:
            require(x[8]=="pos" and x[9]=="limit","wrong destination boundary")
            z=None
            carry=not success  # bool success iff pos < len, by the ABI model
        elif w & 0xffff0fe0 == 0x1a9f07e0:
            x[d]=int(not condition(w>>12&15)) # CSET uses the inverted condition
        elif w & 0xffe00c00 == 0x1a800000:
            x[d]=x[n] if condition(w>>12&15) else x[m]
        elif w & 0xff000010 == 0x54000000:
            if condition(w&15):
                pc+=4*signed(w>>5&0x7ffff,19)
                continue
        elif w==0x3828692a:
            require(is_bool and x[9]=="data" and x[8]=="pos" and success,"wrong bool store")
            require(bool_byte is None and x[10] in (0,1),"incorrect or duplicate bool write")
            bool_byte=x[10]
        elif w==0x91000508:
            require(is_bool and x[8]=="pos" and success,"unchecked cursor arithmetic")
            x[8]="next"
        elif w>>26==0b100101:
            addr=r.base+pc+4*signed(w&0x3ffffff,26)
            require(addr==target and not called and frame==48 and stack.get(0)=="descriptor-copy",
                    "wrong or repeated call")
            if kind=="write_text":
                args=("private-desc","pos",layout,"value")
            elif kind=="write_signed":
                args=("private-desc","pos","value","signed")
            else:
                mode=(layout!=0) if kind=="write_length" else (layout==2)
                args=("private-desc","pos",int(mode),"value")
            require(tuple(x[j] for j in range(4))==args, "wrong call arguments")
            called=True
            x={j:v for j,v in x.items() if 19<=j<=29 or j==31}
            x.update({0:success,1:"next",30:"continuation"})
            z=carry=None
            vector=None
        elif w==0xd65f03c0:
            require(frame==0 and x[0]==0 and all(x.get(j)==v for j,v in saved.items()),"return ABI error")
            break
        else:
            raise ValueError(f"unexpected encoder instruction {w:08x} at offset {pc}")
        require(x[31]==0 and 18 not in x,"illegal XZR or reserved X18 write")
        pc+=4
    else:
        raise ValueError("infinite encoder trace")

    run=advance or not failed
    marking=flag if advance else kind in ("write_length","write_text")
    # Compare symbolic value identities. No unobserved scalar may control a branch.
    updated=run and success
    fail=bool(failed or run and not success)
    marked=bool(compact or updated and layout==1 and marking)
    require(fields=={(0,4):layout,(16,8):("next" if updated else "pos"),(24,1):int(fail),
                    (25,1):int(marked)},"writer fields differ from source advance")
    require(called==(run and not advance and not is_bool),"incorrect conditional call")
    require(bool_byte==(flag if is_bool and updated else None),"incorrect bool buffer state")
    return (int(fields[16,8]=="next") | fields[24,1]<<1 | fields[25,1]<<2 |
            int(called)<<3 | int(bool_byte is not None)<<4 | (bool_byte or 0)<<5)


def prove(rows,out):
    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    source=(HERE/"EncoderCalls.lean.inc").read_text().replace("--TABLE",str(rows))
    fn=out/"EncoderCallsCandidate.lean"
    fn.write_text(source)
    formal=HERE.parent/"lean"
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(formal/".lake/build/lib/lean")]))
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(out),"-o",str(fn.with_suffix(".olean")),
                    str(fn)],cwd=formal,env=env,check=True)
    subprocess.run(["lake","env","leanchecker","EncoderCallsCandidate"],cwd=formal,env=env,check=True)


def run(img,core,out):
    fns=[f for f in core["fns"] if f["name"]["module"]=="encoder" and f["name"]["name"] in NAMES]
    types=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
                                           ("Writer","Layout","Option") for k in ("Struct","Enum"))]
    binding=json.dumps([fns,types],sort_keys=True,separators=(",",":")).encode()
    require(hashlib.sha256(binding).hexdigest()=="a62ec67006dcf6e77e91827e4575b7e97cb1f2c85386eacbc83a6c020f6489ee",
            "Core encoder operations or ABI changed")
    ids={(f["name"]["module"],f["name"]["name"]):i for i,f in enumerate(core["fns"])}
    entries=img.core_entries(core)
    targets={"write_text":("text","write"),"write_signed":("payload","write_signed"),
             "write_length":("payload","put_prefix"),"write_count":("payload","put_prefix")}
    results={}
    rows=[]
    for name in NAMES:
        r=Routine(*entries[ids["encoder",name]])
        target=entries[ids[targets[name]]][0] if name in targets else None
        for state in product(range(3),range(2),range(2),range(2),range(2)):
            rows.append(trace(r,name,target,*state))
        require(len(r.seen)==len(r.words),"uninterpreted encoder words")
        results["encoder::"+name]=len(r.seen)
    prove(rows,out)
    return results
