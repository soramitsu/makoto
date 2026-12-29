"""Raw-bit post-state checks for the complete integer target projections."""
from collections import Counter
from hashlib import sha256
import re
import struct
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path

from execution_dimensions import check
from concrete_scalar_eval import Bits,Machine,mask
import thumb_reset
import integrated_build

ENUMS = {"SRType":"LSL LSR ASR ROR RRX","ShiftType":"LSL LSR ASR ROR",
         "LogicalOp":"AND EOR ORR","MoveWideOp":"N Z K","CountOp":"CLZ CLS CNT",
         "ExtendType":"SXTB SXTH SXTW SXTX UXTB UXTH UXTW UXTX"}
CONSTANTS = {"true":1,"false":0,**{
    f"z{tag}_{v}":i for tag,names in ENUMS.items() for i,v in enumerate(names.split())}}
PRE = """#include "sail.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
"""
DRIVER = """
static unit run(unsigned i, uint64_t *a, sail_int n) {
    switch(i) {
CASES
        default: exit(11);
    }
}
int main(void) {
    _Static_assert(sizeof zPSTATE==32*8 && GMP_NUMB_BITS==64,"width");
    model_init();
    if (z__InitSystem(UNIT)!=UNIT || have_exception) return 10;
    sail_int n;
    CREATE(sail_int)(&n);
    uint64_t in[44];
    for (;;) {
        size_t bytes=fread(in,1,sizeof in,stdin);
        if (!bytes && feof(stdin)) break;
        if (bytes!=sizeof in) return 12;
        bool a32=in[0]<A32_END, thumb=a32 && (in[1]&2);
        uint64_t f=in[3];
        zPSTATE=(struct zProcState){.znRW=a32,.zM=a32?16:0,.zEL=0,.zT=thumb,
            .zN=(f>>3)&1,.zZ=(f>>2)&1,.zC=(f>>1)&1,.zV=f&1,.zQ=(f>>4)&1,.zGE=f>>5};
        struct zProcState before=zPSTATE;
        z__currentCond=14;
        z__ThisInstrEnc=a32?(thumb?z__T32:z__A32):z__A64;
        z__BranchTaken=false;
        zSPESampleInFlight=false;
        z_PC=in[1]; zSP_EL0=in[2];
        for (int j=0;j<31;j++) *gprs[j]=in[4+j];
        if (run(in[0],in+35,n)!=UNIT || have_exception || z__BranchTaken || zSPESampleInFlight)
            return 13;
        before.zN=zPSTATE.zN;
        before.zZ=zPSTATE.zZ;
        before.zC=zPSTATE.zC;
        before.zV=zPSTATE.zV;
        before.zQ=zPSTATE.zQ;
        before.zGE=zPSTATE.zGE;
        if (memcmp(&before,&zPSTATE,sizeof before)) return 14;
        if (before.zN>1 || before.zZ>1 || before.zC>1 || before.zV>1 ||
            before.zQ>1 || before.zGE>15) return 15;
        uint64_t out[34]={z_PC,zSP_EL0,before.zV+2*before.zC+4*before.zZ+
            8*before.zN+16*before.zQ+32*before.zGE};
        for (int j=0;j<31;j++) out[3+j]=*gprs[j];
        if (fwrite(out,1,sizeof out,stdout)!=sizeof out) return 16;
    }
    KILL(sail_int)(&n);
    model_fini();
    return fflush(stdout)!=0;
}
"""
IN = struct.Struct("<44Q")
OUT = struct.Struct("<34Q")
SAMPLES = 192


def driver(model,targets):
    lines = [PRE,thumb_reset.abi(model)]
    definitions = set(re.findall(rb"\n((?:unit zexecute_\w+\([^()\n]+\)|(?:uint64_t|bool) z\w+);)(?=\n)",model))
    regs = [f"zR{i}" for i in range(31)]
    for name in [*regs,"zSP_EL0","zSPESampleInFlight"]:
        decl = ("bool " if name=="zSPESampleInFlight" else "uint64_t ")+name+";"
        check(decl.encode() in definitions,"state declaration "+decl)
        lines.append("extern "+decl)
    lines.append("static uint64_t *const gprs[]={"+",".join("&"+k for k in regs)+"};")
    for tag,items in ENUMS.items():
        decl = f"enum z{tag} {{ "+", ".join(f"z{tag}_{k}" for k in items.split())+" };"
        check(("\n"+decl+"\n").encode() in model,"enum "+tag)
        lines.append(decl)
    cases = []
    is32 = [k.startswith("zexecute_aarch32") for k in targets]
    check(is32==sorted(is32,reverse=True),"A32 order")
    for i,(k,params) in enumerate(targets.items()):
        decl = "unit "+k+"("+(", ".join(t for *_,t in params) or "unit")+");"
        check(decl.encode() in definitions,"wrong prototype "+decl)
        lines.append(decl)
        names = [p[0] for p in params]
        init,args = "",[]
        for j,(_,_,s,t) in enumerate(params):
            if t=="sail_int":
                check(not init,"two GMP arguments")
                init = f"mpz_set_si(n,(int64_t)a[{j}]); "
                args.append("n")
            elif t=="sbits":
                check(s=="bits('datasize)","runtime sbits width")
                args.append(f"(sbits){{a[{names.index('datasize')}],a[{j}]}}")
            else:
                check(t in ("int64_t","uint64_t","bool") or t.removeprefix("enum z") in ENUMS,
                      "unrecognized ABI")
                args.append(f"a[{j}]")
        cases.append(f"        case {i}: {init}return {k}({','.join(args) or 'UNIT'});")
    lines.append(DRIVER.replace("CASES","\n".join(cases)).replace("A32_END",str(sum(is32))))
    return "\n".join(lines).encode()


EDGES = [0,1,2,0x7f,0x80,0x7fff,0x8000,0x7fffffff,0x80000000,0xffffffff,
         0x7fffffffffffffff,1<<63,mask(64),0x7fff8000ffff0001,0x8080808080808080,
         0x5555555555555555,0xaaaaaaaaaaaaaaaa,0xff007f800001ffff]


def trial(k,params,j):
    seed = sha256(k.encode()+bytes([j])).digest()
    def sample(n):
        return int.from_bytes(sha256(seed+n.encode()).digest()[:8],"little")
    a32 = k.startswith("zexecute_aarch32")
    pc = sample("pc")&~(1 if a32 else 3)
    sp = sample("sp")&~15
    flags = (sample("flags")&496)|(j%16) if a32 else j%16
    regs = [sample(f"x{i}") for i in range(31)]
    bound = 15 if a32 else 32
    x = {n:sample(n)%bound for n in ("a","d","dHi","dLo","m","n")}
    if j%5==0: x["d"] = x["n"]
    if j%5==1: x["d"] = x["m"]
    if j%5==2: x["m"] = x["n"]
    if x["dLo"]==x["dHi"]: x["dLo"] = (x["dHi"]+1)%bound
    if not a32 and j%7<3: x["dmn"[j%7]] = 31
    if j<3*len(EDGES):
        if x["m"]<31: regs[x["m"]] = EDGES[j%len(EDGES)]
        if x["n"]<31: regs[x["n"]] = EDGES[(j+j//len(EDGES))%len(EDGES)]
    w = 32 if a32 or "widening_32" in k else 64 if "widening_64" in k else 32<<(j%2)
    lo = sample("lo")%32
    sat = int("_SSAT" in k)+sample("sat")%(16 if "SAT16" in k else 32)
    right = j%2
    x.update(datasize=w,destsize=64 if "widening" in k else w,
             lsbit=lo,msbit=lo+sample("width")%(32-lo),rotation=8*(j%4),
             saturate_to=sat,shift_n=(j//2)%32+right,shift_t=2*right,tbform=right,
             shift_amount=(j//8)%w if j>=8 else w-1,shift_type=(j//2)%4,
             shift=sample("shift")%5,extend_type=(j//2)%8,
             container_size=16<<(sample("container")%(2 if w==32 else 3)),
             opcode=(j//2)%(3 if "movewide" in k else 2),op=(j//2)%3,
             msb=7+8*right,pos=16*(sample("pos")%(w//16)),
             r=sample("r")%w,s=sample("s")%w,
             lsb=sample("lsb")%(64 if "rmif" in k else w),condition=sample("cond")%16)
    args = []
    for n,_,s,t in params:
        if t=="sbits": v = Bits(sample(n),w)
        elif t=="uint64_t": v = Bits(sample(n),int(s[5:-1]))
        elif n in x: v = x[n]
        elif t=="bool": v = sample(n)%2
        elif n=="imm": v = sample(n)%256-(128 if t=="sail_int" else 0)
        else: raise ValueError(n)
        args.append(v)
    return regs,pc,sp,flags,args


def inputs(targets,programs):
    raw,result,stats = bytearray(),bytearray(),{}
    for i,(k,params) in enumerate(targets.items()):
        counts = Counter()
        for j in range(SAMPLES):
            regs,pc,sp,flags,args = trial(k,params,j)
            raw.extend(IN.pack(i,pc,sp,flags,*regs,*(x&mask(64) for x in args),*[0]*(9-len(args))))
            state = Machine(regs,pc,sp,flags,args,CONSTANTS,counts)
            try:
                state.block(programs[k])
            except Exception as exc:
                raise ValueError((k,j,args)) from exc
            result.extend(OUT.pack(*state.result()))
        stats[k] = dict(counts)
    return bytes(raw),bytes(result),stats


def compare(targets,expected,actual):
    check(len(expected)==len(actual)==len(targets)*SAMPLES*OUT.size,"wrong output length")
    if actual!=expected:
        i = next(i for i,(x,y) in enumerate(zip(expected,actual)) if x!=y)//OUT.size
        k = list(targets)[i//SAMPLES]
        x,y = OUT.unpack_from(expected,i*OUT.size),OUT.unpack_from(actual,i*OUT.size)
        raise ValueError((k,i%SAMPLES,[(n,hex(a),hex(b)) for n,(a,b) in enumerate(zip(x,y)) if a!=b]))


def native(driver,lib,obj,gmp,raw):
    with TemporaryDirectory() as folder:
        exe = integrated_build.link(Path(folder),gmp,driver,obj,lib,policy=True)
        r = subprocess.run([exe],input=raw,capture_output=True,cwd=folder,check=True,timeout=120)
        check(not r.stderr,"unexpected diagnostic "+repr(r.stderr[:200]))
        return r.stdout
