"""Symbolically execute the linked prevalidated encoder and its specialized seal.

Witnesses select instruction paths. Every selected branch, access, call argument,
returned length, output byte and ABI restoration is a universal proof obligation.
"""
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import tempfile

from core_expr import Terms, boolean, num
from core_binding import encoded, replay, run_checker
from flow import bound_pointer, signed, words
from macho import Image, require

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / "lean"
MASK = 2**64-1


@dataclass(frozen=True)
class Word:
    term: object
    sample: int


@dataclass(frozen=True)
class Stack:
    offset: int


def lit(n):
    return Word(num(n,64), n & MASK)


@lru_cache(maxsize=128)
def _distance_plan(guarded, block):
    mode = "guarded" if guarded else "branch"
    return json.loads(run_checker("frame_obligations", [mode], [encoded(block)]))


def distance_branch(state, symbol, pc, code, src, dest, size, cap, off, src_len, eq_guard):
    """Apply the checked instruction projection to this path's live symbolic values."""
    count = 7 if eq_guard else 5
    plan = _distance_plan(eq_guard, tuple(code[pc:pc + count]))
    for reg, actual in zip(plan["inputs"], (src, dest, size), strict=True):
        state.eq(state.reg[reg], actual)
    values = [lit(0), off, cap, size, src_len]
    for left, op, right in plan["terms"]:
        values.append(state.op(values[left], op, values[right]))
    state.goals.extend(values[i].term for i in plan["premises"])
    for reg in plan["discard"]:
        state.reg.pop(reg, None)
    state.c = state.z = None
    state.seen.update((symbol, i) for i in range(pc, pc + plan["count"]))
    return pc + plan["delta"]


class FramePath:
    nested_symbols = ("_mk_pending_read_29_1", "_mk_fn40")
    requires = ["the timed compact prefix writer", "the timed read/copy CRC64 helper"]

    def __init__(self, image, length, width, padded=False):
        self.image = image
        self.terms = Terms()
        self.goals = []
        self.seen = set()
        self.width = width
        self.stack = {}
        self.events = []
        def var(name, sample, bits=64):
            return Word(self.terms.var(name,bits),sample)
        self.out = var("out",0x100000)
        self.src = var("src",0x200000)
        self.schema = var("schema",0x300000)
        self.cap = var("cap",65535)
        self.n = var("length",length)
        self.align = var("alignment",16 if padded else 8)
        self.prefix_crc = var("prefixCRC",4321)
        self.final_crc = var("dataCRC",6789)
        self.schema_value = var("schemaBytes",93412,128)
        self.reg = {i:object() for i in range(18,31)}
        self.saved = dict(self.reg)
        self.reg.update(enumerate([self.out,self.cap,self.schema,self.src,self.align]))
        self.sp = Stack(0)
        self.c = self.z = None
        self.pcsets = {}
        self.returns = []
        self.payload = self.op(lit(width),"+",self.n)
        self.padded = padded
        choose = lambda c, a, b: Word(self.terms.select(c.term,a.term,b.term), (a if c.sample else b).sample)
        self.start = choose(self.op(self.align,"==",lit(16)),lit(48),
                            choose(self.op(self.align,"==",lit(32)),lit(64),self.align)) if padded else lit(40)
        self.used = self.op(self.start,"+",self.payload)
        self.after_prefix = self.op(self.start,"+",lit(width))
        self.body = self.op(self.out,"+",self.after_prefix)
        # Indexed Core strings and the Darwin descriptor must designate real
        # disjoint nonwrapping loans. Private stack has a separate provenance.
        bounded = [self.op(self.out,"<=",self.op(lit(MASK),"-",self.cap)),
                   self.op(self.src,"<=",lit(MASK-65544)), self.op(self.schema,"<=",lit(MASK-16))]
        for a,alen,b,blen in [(self.out,self.cap,self.src,lit(65544)),
                              (self.out,self.cap,self.schema,lit(16))]:
            bounded.append(self.op(self.op(self.op(a,"+",alen),"<=",b),"||",
                                   self.op(self.op(b,"+",blen),"<=",a)))
        lo,hi = (0,0) if not length else [(1,127),(128,16383),(16384,65535)][width-1]
        self.domain = bounded + [self.op(lit(lo),"<=",self.n),self.op(self.n,"<=",lit(hi)),
                                 self.op(self.used,"<=",self.cap)]
        alignment = [self.op(self.align,"==",lit(x)) for x in [1,2,4,8]]
        if padded:
            self.domain.extend([self.op(self.align,">=",lit(16)),self.op(self.op(self.align,"&&&",
                                self.op(self.align,"-",lit(1))),"==",lit(0))])
        else:
            self.domain.append(self.op(self.op(alignment[0],"||",alignment[1]),"||",self.op(alignment[2],"||",alignment[3])))
        self.nonempty = length > 0

    def op(self,a,k,b):
        if isinstance(a, Stack):
            require(k in ("+","-") and isinstance(b,Word) and b.term.literal is not None,"nonconstant private pointer")
            delta=signed(b.sample,64)
            return Stack(a.offset+(delta if k=="+" else -delta))
        require(isinstance(a,Word) and isinstance(b,Word),"arithmetic on opaque machine register")
        x,y = a.sample,b.sample
        ops = {"+":lambda:x+y,"-":lambda:x-y,"^^^":lambda:x^y,"&&&":lambda:x&y,"|||":lambda:x|y,">>>":lambda:x>>y,
               "==":lambda:x==y,"!=":lambda:x!=y,"<=":lambda:x<=y,">=":lambda:x>=y,
               "<":lambda:x<y,">":lambda:x>y,"&&":lambda:x and y,"||":lambda:x or y}
        return Word(self.terms.op(a.term,k,b.term),int(ops[k]()) & MASK)

    def eq(self,a,b):
        if isinstance(a,Word) and isinstance(b,Word):
            self.goals.append(self.op(a,"==",b).term)
        else:
            require(a==b,"pointer provenance or callee-saved register changed")

    def inv(self,a):
        return Word(self.terms.no(a.term),int(not a.sample))

    def resize(self,a,bits):
        require(isinstance(a,Word),"partial load of an opaque pointer")
        return Word(self.terms.resize(a.term,bits), a.sample % (1<<bits))

    def cond(self,k):
        if k==0: return self.z
        if k==1: return self.inv(self.z)
        if k==2: return self.c
        if k==3: return self.inv(self.c)
        if k==8: return self.op(self.c,"&&",self.inv(self.z))
        if k==9: return self.op(self.inv(self.c),"||",self.z)
        raise ValueError("unknown condition")

    def branch(self,c):
        self.goals.append(c.term if c.sample else self.terms.no(c.term))
        return bool(c.sample)

    def access(self,addr,size,value=None):
        if isinstance(addr,Stack):
            require(self.sp.offset <= addr.offset and addr.offset+size <= 0,"outside private stack")
            if value is not None:
                for j in range(size):
                    self.stack[addr.offset+j]=(value,j)
                return
            old,off=self.stack[addr.offset]
            require(all(self.stack.get(addr.offset+j)==(old,off+j) for j in range(size)),
                    "mixed or uninitialized stack load")
            if off:
                require(isinstance(old,Word),"partial load of opaque spill")
                old=self.op(old,">>>",self.resize(lit(8*off),old.term.width))
            if size<8: return self.resize(self.resize(old,size*8),64)
            return old
        if value is None:
            if size==16:
                self.eq(addr,self.schema)
                return self.schema_value
            require(size==8,"unexpected public load")
            self.eq(addr,self.op(self.src,"+",lit(65536)))
            return self.n
        self.events.append(("store",addr,size,value))

    def get(self,r,sp=False):
        return self.sp if r==31 and sp else lit(0) if r==31 else self.reg[r]

    def clobber(self):
        for i in range(18): self.reg.pop(i,None)
        # Public calls can overwrite all of v0-v7 and v16-v31, and the upper
        # halves of v8-v15. Forget the full vector rather than assuming an
        # unproved lane survives a call.
        for i in range(32,64): self.reg.pop(i,None)
        self.c=self.z=None

    def call(self,dest):
        if dest==self.image.address("_mk_fn89"):
            desc=self.reg[0]
            require(isinstance(desc,Stack),"invalid slice descriptor")
            self.eq(self.access(desc,8),self.out)
            self.eq(self.access(Stack(desc.offset+8),8),self.cap)
            for i,v in [(1,self.start),(2,lit(1)),(3,self.n)]: self.eq(self.reg[i],v)
            self.events.append(("prefix",))
            self.clobber()
            self.reg[0],self.reg[1]=lit(1),self.after_prefix
        else:
            self.checksum_or_zero(dest)

    def checksum_or_zero(self,dest):
        if dest==self.image.address("_mk_crc64_update"):
            self.events.append(("crc",*(self.reg[i] for i in range(4))))
            first=sum(x[0]=="crc" for x in self.events)==1
            self.clobber()
            self.reg[0]=self.prefix_crc if first and self.nonempty else self.final_crc
        else:
            # Darwin import stubs load an immutable, explicitly bound slot.
            stubs=self.image._section("__TEXT","__stubs")
            require(stubs.addr<=dest and dest+12<=stubs.addr+stubs.size and (dest-stubs.addr)%12==0,"unrecognized call")
            adrp,ldr,br=words(self.image.read(dest,12))
            require(br==0xd61f0200 and self.image.bind_names[bound_pointer(dest,adrp,ldr)]==("_bzero",1,0) and
                    self.image.dylibs[0]=="/usr/lib/libSystem.B.dylib","unexpected import")
            self.events.append(("zero",self.reg[0],self.reg[1]))
            self.clobber()

    def summarize_block(self,symbol,pc,code):
        return None

    def nested_target(self, dest):
        return next((symbol for symbol in self.nested_symbols if self.image.address(symbol) == dest), None)

    def trace(self,symbol,pc=0):
        addr,data=self.image.symbol(symbol)
        code=words(data)
        loop_budget=0
        # This instruction subset has no callee-saved SIMD spill protocol.
        # Reject even temporary changes to D8-D15, including a change later
        # hidden by a caller-saved vector invalidation at BL.
        preserved_vectors=tuple(self.reg.get(i) for i in range(40,48))
        while True:
            require(tuple(self.reg.get(i) for i in range(40,48))==preserved_vectors,
                    "callee-saved SIMD lane changed")
            require(0<=pc<len(code) and loop_budget<500,"path outside checked body")
            loop_budget+=1
            successor=self.summarize_block(symbol,pc,code)
            if successor is not None:
                pc=successor
                continue
            self.seen.add((symbol,pc))
            w=code[pc];d,n,m=w&31,w>>5&31,w>>16&31
            rn=self.get
            if w==0xd65f03c0:
                self.eq(self.reg[30],self.returns[-1] if self.returns else self.saved[30])
                return
            if w & 0xfc000000==0x94000000:
                require(self.sp.offset % 16 == 0,"unaligned stack at ARM64 call")
                dest=addr+4*(pc+signed(w&0x3ffffff,26))
                ret=object()
                self.reg[30]=ret
                nested=self.nested_target(dest)
                if nested:
                    self.returns.append(ret)
                    before={r:self.reg.get(r) for r in range(19,30)}
                    sp=self.sp
                    self.trace(nested)
                    require(self.sp==sp and all(self.reg.get(r)==v for r,v in before.items()),"callee frame changed")
                    self.returns.pop()
                else:
                    self.call(dest)
            elif w&0xfc000000==0x14000000:
                pc+=signed(w&0x3ffffff,26);continue
            elif w&0xff000010==0x54000000:
                if self.branch(self.cond(w&15)):
                    pc+=signed(w>>5&0x7ffff,19);continue
            elif w&0x7e000000==0x34000000:
                v=rn(d)
                if not w>>31: v=self.resize(self.resize(v,32),64)
                z=self.op(v,"==" if not (w>>24&1) else "!=",lit(0))
                if self.branch(z):
                    pc+=signed(w>>5&0x7ffff,19);continue
            elif w&0xffc00000==0xad000000:  # STP Qd, Qt, [Xn,#imm]
                base=self.op(rn(n,True),"+",lit(0))
                offset=16*signed(w>>15&127,7)
                p=Stack(base.offset+offset) if isinstance(base,Stack) else self.op(base,"+",lit(offset))
                self.access(p,16,self.reg[32+d])
                self.access(self.op(p,"+",lit(16)),16,self.reg[32+(w>>10&31)])
            elif w&0x7fe00c10 in (0x7a400000,0x7a400800):  # CCMP X/Wn, Xm/#imm5, #nzcv, cond
                pred=self.cond(w>>12&15)
                b=lit(m) if w&(1<<11) else rn(m)
                a=rn(n)
                if not w>>31:
                    a,b=self.resize(a,32),self.resize(b,32)
                def flag(value, fallback):
                    return Word(self.terms.select(pred.term,value.term,boolean(fallback)),
                                value.sample if pred.sample else int(fallback))
                self.z=flag(self.op(a,"==",b),bool(w&4))
                self.c=flag(self.op(a,">=",b),bool(w&2))
            elif w&0xffe0ffe0==0x2a0003e0:  # MOV Wd,Wm
                self.reg[d]=self.resize(self.resize(rn(m),32),64)
            elif w&0xffc00000 in (0xa9000000,0xa9400000,0x29000000):
                p=self.op(rn(n,True),"+",lit(0)) if isinstance(rn(n,True),Word) else rn(n,True)
                size=4 if (w>>30)&3==0 else 8
                delta=size*signed(w>>15&127,7)
                p=self.op(p,"+",lit(delta)) if isinstance(p,Word) else Stack(p.offset+delta)
                for j,r in enumerate((d,w>>10&31)):
                    q=self.op(p,"+",lit(size*j))
                    if w>>22&1: self.reg[r]=self.access(q,size)
                    else: self.access(q,size,rn(r))
            elif w&0xffffffe0==0x6f00e400:  # MOVI Vd.2D,#0
                self.reg[32+d]=self.resize(lit(0),128)
            elif w&0xffe00c00==0xb8000000:  # STUR Wt,[Xn,#imm9]
                p=rn(n,True)
                self.access(self.op(p,"+",lit(signed(w>>12&511,9))),4,rn(d))
            elif w&0x7f800000 in (0x12000000,0x32000000):  # AND or ORR immediate, W/X
                from crc16 import logic_mask
                v=rn(n) if w>>31 else self.resize(self.resize(rn(n),32),64)
                self.reg[d]=self.op(v,"|||" if w&(1<<29) else "&&&",lit(logic_mask(w)))
            elif w&0xfffffc00 in (0xd3482c00,0xd3441c00):  # UBFX Xd,Xn,#8/#4,#4
                self.reg[d]=self.op(self.op(rn(n),">>>",lit(w>>16&63)),"&&&",lit(15))
            elif w&0xffe0fc00 in (0x38606800,0x38206800):  # LDRB/STRB [Xn,Xm]
                p=self.op(rn(n),"+",rn(m))
                if w>>22&1: self.reg[d]=self.access(p,1)
                else: self.access(p,1,self.resize(self.resize(rn(d),8),64))
            elif w&0xffe00c00==0x38400000:  # LDURB Wd,[Xn,#imm9]
                self.reg[d]=self.access(self.op(rn(n,True),"+",lit(signed(w>>12&511,9))),1)
            elif w&0xffe00c00==0x1a800400 and w&0xffff0fe0!=0x1a9f07e0:  # CSINC, except CSET below
                c=self.cond(w>>12&15)
                a,b=self.resize(rn(n),32),self.op(self.resize(rn(m),32),"+",self.resize(lit(1),32))
                self.reg[d]=self.resize(Word(self.terms.select(c.term,a.term,b.term),(a if c.sample else b).sample),64)
            elif w&0x7e000000==0x36000000:  # TBZ/TBNZ
                bit=((w>>31)<<5)+(w>>19&31)
                test=self.op(self.op(rn(d),"&&&",lit(1<<bit)),"!=" if w>>24&1 else "==",lit(0))
                if self.branch(test):
                    pc+=signed(w>>5&0x3fff,14);continue
            elif w==0xf8696873:
                self.reg[d]=self.access(self.op(rn(n),"+",rn(m)),8)
            elif w==0xb80323ff:
                self.access(self.op(self.sp,"+",lit(0x32)),4,lit(0))
            elif w&0xffc00000 in (0xf9400000,0xf9000000,0x39000000,0x39400000,0x79000000,
                                    0xb9400000,0xb9000000,0x3dc00000,0x3d800000):
                vec=w>>26&1
                size=16 if vec else 1<<(w>>30&3)
                p=self.op(rn(n,True),"+",lit(size*(w>>10&4095)))
                r=d+32 if vec else d
                if w>>22&1:
                    self.reg[r]=self.access(p,size)
                else:
                    val=self.reg[r] if vec else rn(d)
                    self.access(p,size,val if size>=8 else self.resize(self.resize(val,8*size),64))
            elif w&0xffe0ffe0 in (0xaa0003e0,0xaa2003e0):
                self.reg[d]=rn(m) if not w>>21&1 else self.op(lit(MASK),"^^^",rn(m))
            elif w&0xff800000 in (0x52800000,0x92800000,0xd2800000):
                val=(w>>5&65535)<<(16*(w>>21&3))
                self.reg[d]=lit(~val if w&0xff800000==0x92800000 else val)
            elif w&0xffe0fc00==0xca000000: self.reg[d]=self.op(rn(n),"^^^",rn(m))
            elif w&0xffc0fc00==0xd340fc00: self.reg[d]=self.op(rn(n),">>>",lit(m | ((w>>21&1)<<5)))
            elif w&0xffe00c00 in (0x9a800000,0x1a800000):
                c=self.cond(w>>12&15);a,b=rn(n),rn(m)
                self.reg[d]=Word(self.terms.select(c.term,a.term,b.term),(a if c.sample else b).sample)
                if not w>>31: self.reg[d]=self.resize(self.resize(self.reg[d],32),64)
            elif w&0xffff0fe0==0x1a9f07e0:
                c=self.inv(self.cond(w>>12&15))
                self.reg[d]=Word(self.terms.select(c.term,lit(1).term,lit(0).term),int(c.sample))
            elif w&0xfffffc1f==0xf2401c1f:
                self.z=self.op(self.op(rn(n),"&&&",lit(255)),"==",lit(0))
                self.c=Word(boolean(False),0)
            elif w & 0x1f800000 == 0x11000000 or w & 0x7fe0fc00 in (0x0b000000,0x2b000000,0x4b000000,0x6b000000):
                imm=w & 0x1f800000 == 0x11000000
                a=rn(n,imm)
                b=lit((w>>10&4095) << (12 if w&(1<<22) else 0)) if imm else rn(m)
                narrow=not (w>>31)
                if narrow:
                    require(not isinstance(a,Stack),"32-bit SP use")
                    a,b=self.resize(a,32),self.resize(b,32)
                sub=w>>30&1; flags=w>>29&1
                v=self.op(a,"-" if sub else "+",b)
                if flags:
                    self.c=self.op(a,">=",b) if sub else self.op(v,"<",a)
                    self.z=self.op(v,"==",Word(num(0,a.term.width),0))
                if d!=31: self.reg[d]=self.resize(v,64) if narrow else v
                elif not flags:
                    require(imm and isinstance(v,Stack),"invalid SP update")
                    self.sp=v
            else:
                raise ValueError(f"unknown instruction {symbol}+{4*pc:#x}: {w:#x}")
            pc+=1

    def finish(self):
        self.trace("_makoto_encode_prepared")
        require(self.sp==Stack(0) and all(self.reg.get(r)==v for r,v in self.saved.items()),"top-level ABI restoration")
        self.eq(self.reg[0],self.used)
        events=iter(self.events)
        require(next(events)==("prefix",),"missing compact prefix")
        for seed,p,n,dst in ([(lit(MASK),self.op(self.out,"+",self.start),lit(self.width),lit(0)),
                              (self.prefix_crc,self.src,self.n,self.body)] if self.nonempty else
                             [(lit(MASK),self.op(self.out,"+",self.start),lit(1),lit(0))]):
            tag,*vals=next(events)
            require(tag=="crc","unexpected CRC event order")
            for a,b in zip(vals,(seed,p,n,dst),strict=True): self.eq(a,b)
        def store(at,size,v):
            tag,p,sz,stored=next(events)
            require(tag=="store" and sz==size,"incorrect memory effect")
            self.eq(p,self.op(self.out,"+",lit(at)))
            self.eq(self.resize(stored,size*8),self.resize(v,size*8))
        for i,x in enumerate(b"NRT0\0\0"): store(i,1,lit(x))
        store(6,16,self.schema_value);store(22,1,lit(0))
        for i in range(8): store(23+i,1,self.op(self.payload,">>>",lit(8*i)))
        store(39,1,lit(2))
        if self.padded:
            tag,base,count=next(events)
            require(tag=="zero","missing alignment padding")
            self.eq(base,self.op(self.out,"+",lit(40)));self.eq(count,self.op(self.start,"-",lit(40)))
        crc=self.op(lit(MASK),"^^^",self.final_crc)
        for i in range(8): store(31+i,1,self.op(crc,">>>",lit(8*i)))
        require(next(events,None) is None,"extra public memory effect")
        return self.obligation()

    def failed_return(self,direct):
        # The checked prologue spills x19..22, FP and LR, initializes the
        # pending copy length to zero and leaves SP at this private offset.
        # On direct entry preflight proves the earlier writer.failed store is 1.
        self.sp=Stack(-160)
        self.reg={i:object() for i in range(19,31)}
        self.reg[29]=Stack(-16)
        for offset,regs in [(112,(22,21)),(128,(20,19)),(144,(29,30))]:
            for i,r in enumerate(regs):
                self.access(Stack(-160+offset+8*i),8,self.saved[r])
        self.access(Stack(-144),8,lit(0))
        if direct: self.access(Stack(-112),1,lit(1))
        self.domain=[]
        self.trace("_makoto_encode_prepared",94 if direct else 92)
        require(self.sp==Stack(0) and not self.events and all(self.reg.get(r)==self.saved[r] for r in (19,20,21,22,29,30)),
                "failure return modified memory or caller state")
        self.eq(self.reg[0],lit(0))
        return self.obligation("rfl")

    def obligation(self,tactic="bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 1200})"):
        t=self.terms
        def conj(xs):
            total=boolean(True)
            for x in xs: total=t.both(total,x)
            return total
        claim=t.either(t.no(conj(x.term for x in self.domain)),conj(self.goals))
        return t.theorem("frame",claim,tactic)


def verify_case(image,out,cadical,case,archive=None, path_type=FramePath, on_verified=None):
    name,n,width,padded,failure=case
    s=path_type(image,n,width,padded)
    proof=s.finish() if failure is None else s.failed_return(failure)
    folder=(out/name).resolve()
    folder.mkdir(parents=True,exist_ok=True)
    src=folder/"FrameCandidate.lean"
    src.write_text("import Lean\nimport Std.Tactic.BVDecide\nset_option maxRecDepth 65536\n"
                   "set_option linter.unusedVariables false\nset_option maxHeartbeats 2000000\n"+
                   proof+
                   (HERE/"core_axioms.lean.inc").read_text()+f"\nrun_cmd checkCoreAxioms `frame {'true' if failure is None else 'false'}\n")
    env=dict(os.environ,LEAN_PATH=str(folder),MAKOTO_CORE_LRAT_DIR=str(folder),MAKOTO_CORE_CADICAL=cadical)
    env.pop("MAKOTO_CORE_REPLAY_DIR",None)
    if archive is not None and failure is None:
        env["MAKOTO_CORE_REPLAY_DIR"]=str((archive/name).resolve())
        env.pop("MAKOTO_CORE_CADICAL",None)
    subprocess.run(["lean",f"-Dsat.solver={HERE/'core_lrat.sh'}","-DwarningAsError=true","-R",folder,
                    "-o",src.with_suffix(".olean"),src],cwd=FORMAL,env=env,check=True)
    subprocess.run(["leanchecker","FrameCandidate"],cwd=FORMAL,env=env,check=True)
    if failure is None: replay(folder/"problem.cnf",folder/"refutation.lrat")
    if on_verified is not None:
        on_verified(name, s)
    return s.seen


def run(imagepath,out,archive=None, *, path_type=FramePath, on_verified=None):
    image=Image(imagepath)
    stats={}
    seen=set()
    cadical=subprocess.check_output(["lake","env","which","cadical"],cwd=FORMAL,text=True).strip()
    sizes=[("empty",0,1),("small",23,1),("medium",300,2),("large",20000,3)]
    cases=[(name+("-padded" if padded else ""),n,width,padded,None) for padded in (False,True) for name,n,width in sizes]
    cases.extend([("bad-alignment",0,1,False,True),("short-or-oversize",0,1,False,False)])
    for case in cases:
        visited=verify_case(image,out,cadical,case,archive,path_type,on_verified)
        seen.update(visited)
        stats[case[0]]=len(visited)
    return {"image_sha256":hashlib.sha256(image.data).hexdigest(),"partitions":stats,
            "instructions":len(seen),"requires":path_type.requires,
            "domain":"valid disjoint output, schema and Text loans, all u64 alignments, capacities and stored lengths, defined nonwrapping loans",
            "property":"returns the exact compact String frame including padding and CRC64-XZ on success; returns zero with unchanged caller memory on rejection"}


def check_mutations(source, *, release=False):
    from release.prevalidated import ReleaseFrame

    image = Image(source)
    cadical = subprocess.check_output(["lake", "env", "which", "cadical"], cwd=FORMAL, text=True).strip()
    metadata = {"symbols": image.instruction_symbols()}
    if release:
        traced = ReleaseFrame(image, 300, 2, False)
        traced.finish()
        metadata["seen"] = [symbol for symbol, _ in traced.seen]
    mode = "frame-release" if release else "frame"
    for control, data in image.controls(mode, metadata, checker="encoder_controls"):
        with tempfile.TemporaryDirectory(prefix="norito-frame-control-") as folder:
            out = Path(folder)
            candidate = out / "candidate"
            candidate.write_bytes(data)
            changed = Image(candidate)
            try:
                verify_case(changed, out, cadical, control["case"],
                            path_type=ReleaseFrame if release else FramePath)
            except subprocess.CalledProcessError as error:
                if error.returncode != 1 or "lean" not in error.cmd:
                    raise
            except ValueError:
                pass
            else:
                raise AssertionError("accepted changed " + control["label"])
            print("Rejected", control["label"], flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("out", type=Path, nargs="?")
    p.add_argument("--mutations", action="store_true")
    p.add_argument("--release", action="store_true")
    a = p.parse_args()
    if a.mutations and a.out is None:
        check_mutations(a.image, release=a.release)
    elif not a.mutations and a.out is not None and not a.release:
        print(json.dumps(run(a.image, a.out)))
    else:
        p.error("supply an output directory or --mutations [--release]")
