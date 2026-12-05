"""Validate inspect_header and open_frame, including all malformed-input exits."""
import argparse
from dataclasses import dataclass, replace
import json
from pathlib import Path
import struct

from core_binding import binding_digest
from core_expr import Terms, boolean
from frame_kernel import padding, verify as verify_obligation
from flow import signed
from header_write import Descriptor, Header
from macho import Image, require
from prepared_frame import MASK, Stack, Word, lit


@dataclass(frozen=True)
class Sample:
    cap:int=120
    schema_len:int=16
    mismatch:int=-1
    bad:int=-1
    minor:int=0
    flags:int=0
    size:int=5
    crc:int=4321
    # open_frame's certified Header and CRC callees supply the following.
    tag:int=1
    layout:int=0
    align:int=8
    used:int=45
    padding:int=1
    actual:int=4321


class Reader(Header):
    def __init__(self,image,ids,terms,name,s):
        self.image,self.ids,self.terms,self.name=image,ids,terms,name
        self.goals,self.guards,self.returns=[],[],[]
        self.stack,self.result_bytes={},{}
        self.seen=set()
        self.sp=Stack(0)
        self.c=self.z=None
        def var(n,k,bits=64):
            return Word(terms.var(n,bits),k)
        self.in_desc,self.schema_desc,self.dst=var("idsc",0x5000),var("sdsc",0x6000),var("result",0x9000)
        self.data,self.schema=var("input",0x10000),var("schema",0x20000)
        self.cap,self.schema_len=var("capacity",s.cap),var("schemaLen",s.schema_len)
        self.size,self.crc=var("size",s.size),var("checksum",s.crc)
        self.reg={i:object() for i in range(18,31)}
        self.saved=dict(self.reg)
        self.reg[8]=self.dst
        self.reg[0]=self.in_desc
        self.domain=[self.op(self.data,"<=",self.op(lit(MASK),"-",self.cap)),
                     self.op(self.schema,"<=",self.op(lit(MASK),"-",self.schema_len))]
        if name=="inspect_header":
            self.reg[1]=self.schema_desc
            magic=dict(enumerate(b"NRT0\0"))
            self.bytes={}
            for i in (*range(23),39):
                sample=s.minor if i==5 else s.flags if i==39 else magic.get(i,0)
                self.bytes[i]=var(f"wire{i}",sample^(i==s.bad),8)
            self.schema_bytes=[var(f"sch{i}",int(i==s.mismatch),8) for i in range(16)]
            def byte(i,v):
                return self.op(self.resize(self.bytes[i],64),"==",lit(v))
            conditions=[self.op(lit(40),"<=",self.cap),self.op(self.schema_len,"==",lit(16))]
            conditions.extend(byte(i,k) for i,k in {**magic,22:0}.items())
            flags_ok=self.op(self.op(byte(39,0),"||",byte(39,2)),"&&",byte(5,0))
            conditions.append(self.op(flags_ok,"||",self.op(byte(5,1),"&&",byte(39,0))))
            conditions.extend(self.op(self.bytes[6+i],"==",self.schema_bytes[i]) for i in range(16))
            conditions.append(self.op(self.size,"<=",lit(67108864)))
            self.layout=self.choose(byte(5,1),lit(2),self.choose(byte(39,2),lit(1),lit(0)))
        else:
            self.used,self.align=var("used",s.used),var("align",s.align)
            self.tag,self.layout=var("tag",s.tag),var("layout",s.layout)
            self.padding,self.actual=var("allPaddingZero",s.padding),var("actualCRC",s.actual)
            self.domain.extend([self.op(self.tag,"<=",lit(1)),self.op(self.layout,"<=",lit(2)),
                                self.op(self.padding,"<=",lit(1))])
            self.reg.update({1:self.used,2:self.schema_desc,3:self.align})
            op=self.op
            def at(v,k,n): return op(v,k,lit(n))
            pow2=op(at(self.align,"!=",0),"&&",at(op(self.align,"&&&",op(self.align,"-",lit(1))),"==",0))
            start=self.choose(at(self.align,"==",16),lit(48),self.choose(at(self.align,"==",32),lit(64),self.align))
            start=self.choose(op(at(self.layout,"==",2),"||",at(self.align,"<=",8)),lit(40),start)
            self.start=self.choose(pow2,start,lit(0))
            same_crc=op(self.crc,"==",self.choose(op(self.used,"==",self.start),lit(0),self.actual))
            conditions=[at(self.used,">=",40),op(self.used,"<=",self.cap),at(self.tag,"==",1),pow2,
                        op(self.start,"<=",self.used),op(op(self.used,"-",self.start),"==",self.size),
                        op(at(self.start,"==",40),"||",at(self.padding,"==",1)),same_crc]
            # All nonempty buffers begin at non-null pointers on the Darwin ABI.
            self.domain.append(op(at(self.cap,"==",0),"||",at(self.data,"!=",0)))
        self.ok=conditions[0]
        for term in conditions[1:]:
            self.ok=self.op(self.ok,"&&",term)

    def choose(self,c,a,b):
        return Word(self.terms.select(c.term,a.term,b.term),(a if c.sample else b).sample)

    def branch(self,c):
        self.guards.append(c.term if c.sample else self.terms.no(c.term))
        return bool(c.sample)

    def access(self,addr,size,value=None):
        if isinstance(addr,Stack):
            return super().access(addr,size,value)
        if value is not None:
            at=addr.sample-self.dst.sample
            limit=32 if self.name=="inspect_header" else 24
            require(0<=at and at+size<=limit,"public write outside indirect result")
            self.eq(addr,self.op(self.dst,"+",lit(at)))
            width=max(64,size*8)
            data=self.resize(value,width)
            for j in range(size):
                self.result_bytes[at+j]=self.resize(self.op(data,">>>",self.resize(lit(8*j),width)),8)
            return
        for base,p,n in ((self.in_desc,self.data,self.cap),(self.schema_desc,self.schema,self.schema_len)):
            for off,width,data in ((0,16,Descriptor(p,n)),(0,8,p),(8,8,n)):
                target=self.op(base,"+",lit(off))
                if size==width and addr.sample==target.sample:
                    self.eq(addr,target)
                    return data
        require(self.name=="inspect_header" and size==1,"read outside descriptors or decoded header")
        for base,cells,limit in [(self.data,self.bytes,self.cap),(self.schema,self.schema_bytes,self.schema_len)]:
            i=addr.sample-base.sample
            if (isinstance(cells,dict) and i in cells) or (isinstance(cells,list) and 0<=i<len(cells)):
                self.eq(addr,self.op(base,"+",lit(i)))
                self.goals.append(self.op(lit(i),"<",limit).term)
                return self.resize(cells[i],64)
        raise ValueError("unexpected public input read")

    def descriptor(self,r,base,size):
        p=self.reg[r]
        # inspect_header may receive the caller's immutable slice descriptor
        # directly, or a private copy of the same pointer and length.
        self.eq(self.access(p,8),base)
        self.eq(self.access(self.op(p,"+",lit(8)),8),size)

    def call(self,dest):
        if dest==self.ids["read_word"] and self.name=="inspect_header":
            self.descriptor(0,self.data,self.cap)
            off=self.reg[1]
            require(off.sample in (23,31),"invalid wire field")
            self.eq(off,lit(off.sample))
            self.goals.append(self.op(lit(off.sample+8),"<=",self.cap).term)
            self.clobber()
            self.reg[0]=self.size if off.sample==23 else self.crc
        elif self.name == "open_frame" and dest == self.ids.get("inspect_header_bounded", self.ids["inspect_header"]):
            if dest == self.ids.get("inspect_header_bounded"):
                self.eq(self.reg[2], lit(67108864))
            self.descriptor(0,self.data,self.cap)
            self.descriptor(1,self.schema,self.schema_len)
            slot=self.reg[8]
            require(isinstance(slot,Stack),"wrong Header return slot")
            for off,width,value in [(0,1,self.tag),(8,4,self.layout),(16,8,self.size),(24,8,self.crc)]:
                self.access(Stack(slot.offset+off),width,value)
            self.clobber()
        elif self.name=="open_frame" and dest==self.ids["crc"]:
            self.eq(self.reg[0],lit(0))
            self.eq(self.reg[1],self.op(self.data,"+",self.start))
            self.eq(self.reg[2],self.size)
            self.goals.append(self.op(self.used,"<=",self.cap).term)
            self.goals.append(self.op(self.used,">",self.start).term)
            self.clobber()
            self.reg[0]=self.actual
        else:
            raise ValueError("uncertified reader call")

    def summarize_block(self,symbol,pc,code):
        if code[pc] not in (0x3840150a,0x3840152a) or self.name!="open_frame":
            return super().summarize_block(symbol,pc,code)
        pointer=code[pc]>>5&31
        counter=9 if pointer==8 else 8
        # LDRB W10,[X8],#1; CBNZ W10,fail; SUBS X9,X9,#1; B.NE head.
        # FramePadding.lean proves the corresponding guarded byte loop for all
        # counts. Its two successors and live pointer/count inputs come from
        # the actual instructions and the caller's symbolic state.
        require(code[pc+1]&0xff00001f==0x3500000a and code[pc+2]==(0xf1000400|counter<<5|counter) and
                code[pc+3]&0xff00001f==0x54000001 and pc+3+signed(code[pc+3]>>5&0x7ffff,19)==pc,
                "changed padding loop control")
        self.eq(self.reg[pointer],self.op(self.data,"+",lit(40)))
        self.eq(self.reg[counter],self.op(self.start,"-",lit(40)))
        for c in (self.op(self.start,">",lit(40)),self.op(self.start,"<=",self.used),self.op(self.used,"<=",self.cap)):
            self.goals.append(c.term)
        self.seen.update((symbol,i) for i in range(pc,pc+4))
        for r in (8,9,10):
            self.reg.pop(r,None)
        self.c=self.z=None
        return pc+4 if self.branch(self.op(self.padding,"==",lit(1))) else pc+1+signed(code[pc+1]>>5&0x7ffff,19)

    def result(self,entry):
        self.trace(entry)
        require(self.sp==Stack(0) and all(self.reg.get(i)==v for i,v in self.saved.items()),"reader ABI changed")
        require(all(r<=33 for r in self.reg),"unexpected vector clobber")
        length=32 if self.name=="inspect_header" else 24
        require(set(self.result_bytes)==set(range(length)),"indirect option return incompletely written")
        ok=bool(self.ok.sample)
        self.goals.append(self.ok.term if ok else self.terms.no(self.ok.term))
        fields=[lit(int(ok))]+([self.layout,self.size,self.crc] if length==32 else [self.start,self.layout])
        if not ok:
            fields=[lit(0)]*(length//8)
        for i,word in enumerate(fields):
            for j in range(8):
                self.eq(self.result_bytes[8*i+j],self.resize(self.op(word,">>>",lit(8*j)),8))
        def conj(xs):
            out=boolean(True)
            for x in xs: out=self.terms.both(out,x)
            return out
        return conj(self.guards),conj(self.goals),conj(c.term for c in self.domain)


def bind(image,core):
    all_fns=[(i,f) for i,f in enumerate(core["fns"]) if f["name"]["module"]=="frame"]
    relevant=[f for _,f in all_fns if f["name"]["name"] in ("inspect_header","open_frame","payload_start")]
    layouts=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
            ("Layout","Option","Header","Frame") for k in ("Enum","Struct"))]
    if any(f["name"]["name"] == "inspect_header_bounded" for _, f in all_fns):
        # The separate streaming theorem covers both the bounded routine and
        # the protocol-default wrapper. Here we bind the unchanged caller.
        relevant = [f for f in relevant if f["name"]["name"] != "inspect_header"]
        expected = "4145136848d346bba10d04f3fc9759b3da58fe139f5df9198cfac9476be52b3d"
    else:
        expected = "c4dd5039eaa1789ddb2d45dfab0c9b8b9c44b6014f669a6a46d55ba0fafdbe22"
    require(binding_digest(core, [relevant, layouts], source_locations=False) == expected,
            "frame reader Core implementation or layout changed")
    entries=image.core_entries(core)
    fn={f["name"]["name"]:f"_mk_fn{i}" for i,f in all_fns}
    ids={f["name"]["name"]:entries[i][0] for i,f in all_fns}
    ids["crc"]=image.address("_mk_crc64_xz_copy")
    return fn,ids


def generate(image,entry,ids,name):
    terms=Terms()
    coverage=boolean(False)
    claims=boolean(True)
    seen=set()
    paths=set()
    if name=="inspect_header":
        cases=[Sample(),Sample(schema_len=8),Sample(size=100000000)]
        cases += [Sample(bad=i) for i in (0,1,2,3,4,22)]
        cases += [Sample(mismatch=i) for i in range(16)]
        cases += [Sample(minor=m,flags=f) for m,f in [(0,1),(0,2),(1,0),(1,2),(2,0)]]
    else:
        cases=[Sample(used=4),Sample(used=200),Sample(tag=0),Sample(align=3)]
        # All power-of-two classes in the source header offset calculation
        # must meet the same postcondition, including very large alignments.
        for align,layout,start in [(8,0,40),(16,2,40),(16,0,48),(32,0,64),(64,0,64)]:
            bas=Sample(align=align,layout=layout)
            for n in (start-1,start,start+5,start+7):
                cases.append(replace(bas,used=n))
            for n in (0,5):
                for crc in (0,65,4321):
                    cases.append(replace(bas,used=start+n,size=n,crc=crc))
            if start>40:
                cases.append(replace(bas,used=start+5,padding=0))
    for sample in cases:
        path=Reader(image,ids,terms,name,sample)
        selected,holds,domain=path.result(entry)
        seen.update(path.seen)
        paths.add(selected)
        coverage=terms.either(coverage,selected)
        claims=terms.both(claims,terms.either(terms.no(selected),holds))
    total=terms.either(terms.no(domain),terms.both(claims,coverage))
    return terms.theorem("reader",total,"bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})"),len(seen),len(paths)


def mutation_controls(image,entry,ids,name):
    addr,code=image.symbol(entry)
    words=struct.unpack(f"<{len(code)//4}I",code)
    cases=([(0x7101395f,1<<10,Sample()),(0x3940192c,1<<10,Sample(bad=6,mismatch=0)),
            (0x528002e1,1<<5,Sample()),(0x528003e1,1<<5,Sample()),
            (0xa900cd28,1<<5,Sample())] if name=="inspect_header" else
           [(0xeb170288,1<<5,Sample()),(0x394003e8,1<<10,Sample()),
            (0x3840150a,1<<5,Sample(align=16,used=53)),(0xf1000529,1<<10,Sample(align=16,used=53)),
            (0xf9000677,1<<5,Sample())])
    if name=="open_frame" and 0x3840152a in words:
        cases=[(0xeb180288,1<<5,Sample()),(0x394003e8,1<<10,Sample()),
               (0x3840152a,1<<5,Sample(align=16,used=53)),(0xf1000508,1<<10,Sample(align=16,used=53)),
               (0xf9000678,1<<5,Sample())]
    if name == "open_frame" and "inspect_header_bounded" in ids:
        # Passing another maximum changes which otherwise valid headers open.
        cases.append((0x52a08002, 1 << 5, Sample()))
    class Mutant:
        def __init__(self,data): self.data=data
        def symbol(self,symbol):
            require(symbol==entry,"unexpected reader mutation symbol")
            return addr,self.data
    for word,flip,sample in cases:
        pos=words.index(word)
        mutated=bytearray(code)
        struct.pack_into("<I",mutated,4*pos,word^flip)
        try:
            Reader(Mutant(mutated),ids,Terms(),name,sample).result(entry)
        except (ValueError,KeyError,IndexError):
            continue
        raise ValueError(f"{name} mutation survived at {pos}")
    return len(cases)


def verify(image,entries,ids,name,folder):
    bounded = "inspect_header_bounded" in ids
    require(not (name == "inspect_header" and bounded), "the streaming header checker owns this wrapper")
    proof,count,paths=generate(image,entries[name],ids,name)
    if name=="open_frame":
        padding(Path(folder)/"padding")
    verify_obligation(folder,"FrameReadCandidate","reader",proof)
    return {"name":"frame::"+name,"reachable_words":count,"exhaustive_paths":paths,
            "mutation_checks":mutation_controls(image,entries[name],ids,name),
            "domain":"valid Darwin slice and indirect Option return ABI, all input lengths and byte values",
            "assumes":["frame::read_word"] if name=="inspect_header" else [
                "frame::inspect_header_bounded" if bounded else "frame::inspect_header","_mk_crc64_xz_copy"]}


def run(image,core,out):
    entries,ids=bind(image,core)
    names = ("open_frame",) if "inspect_header_bounded" in ids else ("inspect_header", "open_frame")
    return [verify(image,entries,ids,n,Path(out)/n) for n in names]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("image",type=Path)
    p.add_argument("core",type=Path)
    p.add_argument("--entry",choices=["inspect_header","open_frame"],required=True)
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    image=Image(a.image)
    fn,ids=bind(image,json.loads(a.core.read_bytes()))
    print(json.dumps(verify(image,fn,ids,a.entry,a.output),sort_keys=True))
