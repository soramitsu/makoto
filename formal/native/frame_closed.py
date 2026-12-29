"""Check closed native frame fixtures by interpreting private storage and proved calls.

The only initial state read is an arbitrary process canary, preserved verbatim.
Call summaries use the independently proved complete frame contracts. Undefined
result fields, padding and caller-saved registers stay unreadable.
"""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import struct

from core_expr import Terms, boolean, num
from crc16 import logic_mask
from crc64_edges import POLY
from macho import signed
from core_binding import FORMAL
from macho import Image, require
from prepared_frame import FramePath, MASK, Stack, Word, lit


@dataclass(frozen=True)
class CanaryPointer:
    pass


def scalar(value):
    require(isinstance(value, Word) and value.term.literal is not None, "nonconstant fixture value")
    return value.term.literal


def constant(value, bits):
    return Word(num(value,bits), value % (1<<bits))


def wire_crc(data):
    state = MASK
    for byte in data:
        state ^= byte
        for _ in range(8):
            state = (state>>1) ^ (POLY if state&1 else 0)
    return state ^ MASK


class Fixture(FramePath):
    nested_symbols=()

    def __init__(self,image,ids):
        self.image,self.ids,self.terms=image,ids,Terms()
        self.reg={i:object() for i in range(18,31)}
        self.reg.update({i:object() for i in range(40,48)})
        self.saved=self.reg.copy()
        self.ncalls=0
        self.canary=Word(self.terms.var("processCanary",64),1234)
        self.sp,self.stack=Stack(0),{}
        self.seen,self.calls=set(),set()
        self.goals,self.returns=[],[]
        self.c=self.z=None

    def op(self,a,k,b):
        if isinstance(a,CanaryPointer):
            require(k=="+" and scalar(b)==0,"unexpected offset from the stack guard address")
            return a
        return super().op(a,k,b)

    def access(self,addr,size,value=None):
        if not isinstance(addr,Stack):
            require(value is None,"external fixture store")
            if isinstance(addr,CanaryPointer):
                require(size==8,"incorrect Darwin stack guard width")
                return self.canary
            absolute=scalar(addr)
            if absolute in self.image.bind_names:
                require(size==8 and self.image.bind_names[absolute]==("___stack_chk_guard",1,0)
                        and self.image.dylibs[0]=="/usr/lib/libSystem.B.dylib","unknown mutable global")
                return CanaryPointer()
            return constant(int.from_bytes(self.image.read(absolute,size),"little"),max(64,8*size))
        require(self.sp.offset<=addr.offset and addr.offset+size<=0,"fixture outside private stack")
        if value is not None:
            return super().access(addr,size,value)
        cells=[self.stack.get(addr.offset+i) for i in range(size)]
        require(all(cell is not None for cell in cells),"fixture read of undefined local byte")
        old,off=cells[0]
        if off==0 and all(cell==(old,j) for j,cell in enumerate(cells)) and not isinstance(old,Word):
            require(size==8,"partial private pointer or spill load")
            return old
        if off==0 and isinstance(old,Word) and old.term.width==size*8 and all(
                cell==(old,j) for j,cell in enumerate(cells)):
            return self.resize(old,max(64,8*size))
        value=sum(((scalar(prior)>>(8*j))&255)<<(8*i) for i,(prior,j) in enumerate(cells))
        return constant(value,max(64,8*size))

    def summarize_block(self,symbol,pc,code):
        w=code[pc];d=w&31;n=(w>>5)&31
        if w & 0xffc00000 in (0xa9800000,0xa8c00000):
            # Save a pair while allocating a frame, or restore it before popping.
            other=w>>10&31
            delta=signed(w>>15&127,7)*8
            require(n==31 and d!=other and 31 not in (d,other) and delta%16==0,
                    "invalid stack writeback pair")
            if w & (1<<22):
                require(delta>0 and self.sp.offset+delta<=0,"invalid frame pop")
                self.reg[d]=self.access(self.sp,8)
                self.reg[other]=self.access(Stack(self.sp.offset+8),8)
                self.sp=Stack(self.sp.offset+delta)
            else:
                require(delta<0,"invalid frame allocation")
                self.sp=Stack(self.sp.offset+delta)
                self.access(self.sp,8,self.get(d))
                self.access(Stack(self.sp.offset+8),8,self.get(other))
        elif w & 0xfffffc1f == 0x72001c1f:  # TST Wn, #255
            self.z=self.op(self.op(self.get(n),"&&&",lit(255)),"==",lit(0))
            self.c=Word(boolean(False),0)
        elif w & 0xffe0fc00 == 0x2a000000:
            self.reg[d]=self.resize(self.op(self.resize(self.get(n),32),"|||",
                                            self.resize(self.get(w>>16&31),32)),64)
        elif w&0x9f000000==0x90000000:
            imm=((w>>5&0x7ffff)<<2)|(w>>29&3)
            addr=self.image.address(symbol)+pc*4
            self.reg[d]=lit((addr&~4095)+4096*signed(imm,21))
        elif w&0xbff8fc00==0x0f00e400 or w&0xfff8fc00==0x6f00e400:
            byte=(w>>5&31)|((w>>16&7)<<5)
            if w&(1<<29):
                lane=sum((255 if byte>>j&1 else 0)<<(8*j) for j in range(8))
                value=lane|(lane<<64)
            else:
                value=int.from_bytes(bytes([byte])*(16 if w&(1<<30) else 8),"little")
            self.reg[32+d]=constant(value,128)
        elif w&0x7f800000==0x12800000 or w&0x7f800000==0x72800000:
            wide=w>>31;shift=16*(w>>21&3)
            require(wide or shift<32,"reserved MOV wide shift")
            imm=(w>>5&65535)<<shift
            value=(scalar(self.get(d))&~(65535<<shift))|imm if w&(1<<29) else ~imm
            self.reg[d]=lit(value & (MASK if wide else 0xffffffff))
        elif w&0x7f800000==0x52000000:
            value=scalar(self.get(n)) ^ logic_mask(w)
            self.reg[d]=lit(value if w>>31 else value&0xffffffff)
        elif w&0x3b200c00==0x38000000 or w&0x3b000000==0x39000000:
            # Decode LDR/STR (unsigned immediate and signed unscaled forms)
            # for scalar GPRs and the B/H/S/D/Q low lane of a vector register.
            opc=w>>22&3; vec=bool(w&(1<<26)); size=1<<(w>>30&3)
            if opc>=2:
                require(vec and size==1,"non-fixture signed load or prefetch")
                size=16
            offset=size*(w>>10&4095) if w&(1<<24) else signed(w>>12&511,9)
            addr=self.op(self.get(n,True),"+",lit(offset))
            if opc&1:
                val=self.access(addr,size)
                if vec: val=self.resize(self.resize(val,8*size),128)
                elif size<8: val=self.resize(self.resize(val,8*size),64)
                if vec or d!=31: self.reg[d+32 if vec else d]=val
            else:
                self.access(addr,size,self.reg[32+d] if vec else self.get(d))
        else:
            return None
        self.seen.add((symbol,pc))
        return pc+1

    def descriptor(self,r):
        desc=self.get(r)
        require(isinstance(desc,Stack),"non-private fixture descriptor")
        base=self.access(desc,8);length=scalar(self.access(Stack(desc.offset+8),8))
        require(isinstance(base,Stack) and self.sp.offset<=base.offset<=base.offset+length<=0,
                "invalid private fixture slice")
        return base.offset,length

    def bytes(self,at,n):
        return bytes(scalar(self.access(Stack(at+i),1)) for i in range(n))

    def put(self,at,data):
        for i,v in enumerate(data):
            self.access(Stack(at+i),1,lit(v))

    def exclusive(self,base,n,other,m):
        require(not n or not m or base+n<=other or other+m<=base,"overlapping fixture loans")

    def header(self,base,cap,schema,layout,start,size):
        require(len(schema)==16 and layout in (0,1,2) and 40<=start<=cap and size<=67108864,
                "invalid write_header call domain")
        self.put(base,b"NRT0\0"+bytes([int(layout==2)])+schema+b"\0"+size.to_bytes(8,"little"))
        self.put(base+39,bytes([2 if layout==1 else 0])+bytes(start-40))

    def call(self,dest):
        name=self.ids.get(dest)
        require(name is not None,"unknown call or reached assertion failure")
        self.calls.add(name)
        self.ncalls+=1
        result={}
        def no_descriptor_overlap(at,size,*regs):
            for r in regs:
                self.exclusive(at,size,self.get(r).offset,16)
        if name=="crc":
            require(scalar(self.get(0))==0,"fixture CRC unexpectedly requires a destination")
            base=self.get(1);n=scalar(self.get(2))
            require(isinstance(base,Stack) and self.sp.offset<=base.offset<=base.offset+n<=0,
                    "invalid private CRC input")
            result[0]=lit(wire_crc(self.bytes(base.offset,n)))
        elif name=="write_word":
            base,cap=self.descriptor(0);off=scalar(self.get(1));value=scalar(self.get(2))
            no_descriptor_overlap(base,cap,0)
            require(off+8<=cap,"write_word outside slice")
            self.put(base+off,value.to_bytes(8,"little"))
            result[0]=lit(0)
        elif name in ("write_header","write_frame"):
            base,cap=self.descriptor(0);schema,slen=self.descriptor(1)
            self.exclusive(base,cap,schema,slen)
            no_descriptor_overlap(base,cap,0,1)
            layout=scalar(self.get(2)); arg=scalar(self.get(3))
            require(layout<=2,"invalid Norito Layout")
            if name=="write_header":
                self.header(base,cap,self.bytes(schema,slen),layout,arg,scalar(self.get(4)))
                result[0]=lit(0)
            else:
                payload,plen=self.descriptor(4);n=scalar(self.get(5))
                self.exclusive(base,cap,payload,plen)
                no_descriptor_overlap(base,cap,4)
                start=0 if not arg or arg&(arg-1) else (40 if layout==2 else (40+arg-1)//arg*arg)
                if start and slen==16 and start+n<=cap and n<=min(67108864,plen):
                    data=self.bytes(payload,n)
                    self.header(base,cap,self.bytes(schema,slen),layout,start,n)
                    self.put(base+start,data)
                    self.put(base+31,wire_crc(data).to_bytes(8,"little"))
                    result[1]=lit(start+n)
                # Option's tag occupies only the low byte of X0. Higher bits
                # are unspecified even if this particular callee clears them.
                upper=self.terms.resize(self.terms.var(f"unusedTagBits{self.ncalls}",56),64)
                raw=self.terms.op(self.terms.op(upper,"<<<",lit(8).term),"|||",lit(int(1 in result)).term)
                result[0]=Word(raw,int(1 in result))
        else:
            require(name in ("inspect_header", "inspect_header_bounded"), "unsupported frame callee")
            maximum = scalar(self.get(2)) if name == "inspect_header_bounded" else 67108864
            base,cap=self.descriptor(0);schema,slen=self.descriptor(1)
            slot=self.get(8)
            require(isinstance(slot,Stack) and self.sp.offset<=slot.offset<=-32,"invalid Header result")
            no_descriptor_overlap(slot.offset,32,0,1)
            self.exclusive(slot.offset,32,base,cap);self.exclusive(slot.offset,32,schema,slen)
            # The contract leaves padding and inactive variant fields unconstrained.
            for i in range(32):
                self.stack.pop(slot.offset+i,None)
            active=False
            if cap>=40 and slen==16:
                hdr=self.bytes(base,40)
                minor,flags=hdr[5],hdr[39]
                size=int.from_bytes(hdr[23:31],"little")
                active=(hdr[:5]==b"NRT0\0" and ((minor==0 and flags in (0,2)) or (minor,flags)==(1,0))
                        and hdr[22]==0 and hdr[6:22]==self.bytes(schema,slen) and size<=maximum)
                if active:
                    layout=2 if minor else (1 if flags else 0)
                    self.access(Stack(slot.offset+8),4,lit(layout))
                    self.put(slot.offset+16,hdr[23:39])
            self.access(slot,1,lit(int(active)))
        # Darwin preserves the low 64 bits of v8-v15. These particular
        # fixtures never access their upper lanes; reject writes to any of
        # these opaque registers and restore their saved low-lane identities.
        require(all(self.reg.get(r)==self.saved[r] for r in range(40,48)),"modified a callee-saved vector")
        self.clobber()
        self.reg.update({r:self.saved[r] for r in range(40,48)})
        self.reg.update(result)

    def check(self,name):
        self.trace(name)
        require(self.sp==Stack(0) and all(self.reg.get(i)==v for i,v in self.saved.items()),
                "fixture did not restore caller ABI")
        require(scalar(self.reg[0])==0,"wrong Unit representation")
        self.eq(self.reg[0],lit(0))
        claim=boolean(True)
        for t in self.goals: claim=self.terms.both(claim,t)
        return self.terms.theorem("closed"+name.rsplit("fn",1)[1],claim,"simp +zetaDelta")


def reject_mutations(image,ids,sym,seen):
    """A bad Unit, broken canary load and forged call must each be rejected."""
    address,body=image.symbol(sym)
    words=list(struct.unpack(f"<{len(body)//4}I",body))
    pcs=sorted(i for _,i in seen)
    edits = [(max(i for i in pcs if words[i] == 0x52800000), 0x52800020)]
    if words == [0x52800000, 0xd65f03c0]:
        edits.append((1, 0x14000000))
    else:
        edits += [(next(i for i in pcs if words[i]&0xffc00000==0xf9400000),None),
                  (next(i for i in pcs if words[i]&0xfc000000==0x94000000),0x94000000)]
    for pc,word in edits:
        data=bytearray(body)
        struct.pack_into("<I",data,4*pc,word if word is not None else words[pc]^(1<<10))
        class Changed:
            def symbol(self,k):return (address,data) if k==sym else image.symbol(k)
            def __getattr__(self,k):return getattr(image,k)
        try:
            Fixture(Changed(),ids).check(sym)
        except (ValueError,KeyError,IndexError):
            continue
        raise ValueError(f"closed frame mutation survived in {sym}+{pc*4:#x}")
    return len(edits)


def run(image,core,out):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=True)
    entries=image.core_entries(core)
    ids={entries[i][0]:f["name"]["name"] for i,f in enumerate(core["fns"])
         if f["name"]["module"]=="frame" and f["name"]["name"] in
         ("write_frame","write_header","write_word","inspect_header","inspect_header_bounded")}
    ids[image.address("_mk_crc64_xz_copy")]="crc"
    wanted={"in_place_and_prepared_frames_agree","checksum_and_alignment","invalid_output_is_atomic",
            "rejects_malformed_frames","streamed_header_and_checksum"}
    if "inspect_header_bounded" in ids.values():
        wanted.update(("streamed_header_uses_the_protocol_payload_limit",
                       "segmented_checksum_has_identical_crc_across_each_join"))
    rows=[]; proofs=[]
    for i,f in enumerate(core["fns"]):
        name=f["name"]["name"]
        if f["name"]["module"]!="frame" or name not in wanted:continue
        require(f["ret"]=="Unit" and not any(f[k] for k in ("params","requires","effects")),
                "not a pure total closed source fixture")
        sym=f"_mk_fn{i}"
        require(image.symbol(sym)==entries[i],"wrong relocated Core fixture entry")
        fx=Fixture(image,ids);proofs.append(fx.check(sym))
        rows.append({"name":"frame::"+name,"reachable_words":len(fx.seen),
                     "mutation_checks":reject_mutations(image,ids,sym,fx.seen),"assumes":sorted(fx.calls),"domain":"closed pure Unit; arbitrary caller state and process canary"})
    require(len(rows)==len(wanted),"missing frame fixture")
    src=out/"ClosedFrame.lean"
    src.write_text("import Lean\nset_option linter.unusedVariables false\n"+"\n".join(proofs)+
                   (Path(__file__).parent/"core_axioms.lean.inc").read_text()+
                   "".join(f"\nrun_cmd checkCoreAxioms `closed{i} false\n" for i,f in enumerate(core["fns"])
                           if f["name"]["module"]=="frame" and f["name"]["name"] in wanted))
    env=dict(os.environ,LEAN_PATH=str(out))
    subprocess.run(["lean","-DwarningAsError=true","-R",out,"-o",src.with_suffix(".olean"),src],
                   env=env,cwd=FORMAL,check=True)
    subprocess.run(["leanchecker","ClosedFrame"],env=env,cwd=FORMAL,check=True)
    return rows


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("image",type=Path);p.add_argument("core",type=Path);p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    print(json.dumps(run(Image(a.image),json.loads(a.core.read_bytes()),a.output),sort_keys=True))
