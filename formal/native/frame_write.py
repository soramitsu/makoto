"""Prove frame::seal_frame and frame::write_frame by composing linked callees.

A finite collection of witnesses discovers traces. The final SAT query proves
that their machine predicates cover the complete input domain. On each trace it
compares the option result and the complete ordered list of public memory effects
against the return and write order in the corresponding checked Core routine.
"""
import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import struct

from core_expr import Terms, boolean
from frame_kernel import audit_module, verify as verify_obligation
from slice_distance import branch as distance_branch
from header_write import Descriptor, Header
from macho import Image, require
from prepared_frame import MASK, Stack, Word, lit


@dataclass(frozen=True)
class Sample:
    align: int = 8
    cap: int = 100
    length: int = 45
    schema: int = 16
    src: int = 60


class PathProof(Header):
    def __init__(self,image,ids,terms,mode,s):
        self.image,self.ids,self.terms,self.mode=image,ids,terms,mode
        self.goals,self.branch_conditions,self.events,self.returns=[],[],[],[]
        self.stack={}
        self.sp=Stack(0)
        self.seen=set()
        self.c=self.z=None
        def var(name,value):
            return Word(terms.var(name,64),value)
        self.out,self.schema,self.src=var("out",0x10000),var("schema",0x20000000),var("src",0x40000000)
        self.desc,self.schema_desc,self.src_desc=var("od",0x5000),var("sd",0x6000),var("pd",0x7000)
        self.cap,self.schema_len,self.src_len=var("cap",s.cap),var("schemaLen",s.schema),var("srcLen",s.src)
        self.n,self.align,self.layout=var("n",s.length),var("align",s.align),var("layout",1)
        self.crc=var("wireCRC",1234)
        self.reg={i:object() for i in range(18,31)}
        self.saved=dict(self.reg)
        args=[self.desc,self.schema_desc,self.layout,self.align]
        args += [self.n] if mode=="seal_frame" else [self.src_desc,self.n]
        self.reg.update(enumerate(args))
        def cond(c,x,y):
            return Word(terms.select(c.term,x.term,y.term),x.sample if c.sample else y.sample)
        op=self.op
        def test(v,k,n):
            return op(v,k,lit(n))
        pow2=op(test(self.align,"!=",0),"&&",test(op(self.align,"&&&",op(self.align,"-",lit(1))),"==",0))
        normal=cond(test(self.align,"==",16),lit(48),
                    cond(test(self.align,"==",32),lit(64),self.align))
        actual=cond(op(test(self.layout,"==",2),"||",test(self.align,"<=",8)),lit(40),normal)
        self.start=cond(pow2,actual,lit(0))
        self.size=op(self.n,"-",self.start) if mode=="seal_frame" else self.n
        self.used=self.n if mode=="seal_frame" else op(self.start,"+",self.n)
        ok=[test(self.start,"!=",0),test(self.schema_len,"==",16),test(self.size,"<=",67108864)]
        if mode=="seal_frame":
            ok += [op(self.start,"<=",self.n),op(self.n,"<=",self.cap)]
        else:
            ok += [op(self.start,"<=",self.cap),op(self.n,"<=",self.src_len),
                   op(self.n,"<=",op(self.cap,"-",self.start))]
        self.ok=ok[0]
        for c in ok[1:]:
            self.ok=op(self.ok,"&&",c)
        self.domain=[test(self.layout,"<=",2)]
        buffers=[(self.out,self.cap),(self.schema,self.schema_len)]
        if mode=="write_frame":
            buffers.append((self.src,self.src_len))
        for p,n in buffers:
            self.domain.extend([op(p,"<=",op(lit(MASK),"-",n)),
                                op(test(n,"==",0),"||",test(p,"!=",0))])
        for p,n in buffers[1:]:
            ordered=op(op(op(self.out,"+",self.cap),"<=",p),"||",op(op(p,"+",n),"<=",self.out))
            empty=op(test(self.cap,"==",0),"||",test(n,"==",0))
            self.domain.append(op(empty,"||",ordered))

    def branch(self,c):
        self.branch_conditions.append(c.term if c.sample else self.terms.no(c.term))
        return bool(c.sample)

    def access(self,addr,size,value=None):
        if isinstance(addr,Stack):
            return super().access(addr,size,value)
        require(value is None,"unexpected public store outside certified callee")
        for base,p,n in ((self.desc,self.out,self.cap),(self.schema_desc,self.schema,self.schema_len),
                         (self.src_desc,self.src,self.src_len)):
            for offset,width,data in ((0,16,Descriptor(p,n)),(0,8,p),(8,8,n)):
                target=self.op(base,"+",lit(offset))
                if width==size and addr.sample==target.sample:
                    self.eq(addr,target)
                    return data
        raise ValueError("read outside ABI descriptor")

    def descriptor(self,reg,base,size):
        addr=self.reg[reg]
        require(isinstance(addr,Stack),"wrong header or word descriptor pointer")
        self.eq(self.access(addr,8),base)
        self.eq(self.access(Stack(addr.offset+8),8),size)

    def call(self,dest):
        if dest==self.ids["write_header"]:
            self.descriptor(0,self.out,self.cap)
            self.descriptor(1,self.schema,self.schema_len)
            for r,value in ((2,self.layout),(3,self.start),(4,self.size)):
                self.eq(self.reg[r],value)
            # The callee may only be composed after every precondition holds.
            for c in (self.op(lit(40),"<=",self.start),self.op(self.start,"<=",self.cap),
                      self.op(self.schema_len,"==",lit(16)),self.op(self.size,"<=",lit(67108864))):
                self.goals.append(c.term)
            self.events.append("header")
        elif dest==self.ids["crc"]:
            start=self.op(self.out,"+",self.start)
            self.eq(self.reg[0],lit(0) if self.mode=="seal_frame" else start)
            self.eq(self.reg[1],start if self.mode=="seal_frame" else self.src)
            self.eq(self.reg[2],self.size)
            self.events.append("crc")
            self.clobber()
            self.reg[0]=self.crc
            return
        elif dest==self.ids["write_word"]:
            self.descriptor(0,self.out,self.cap)
            self.eq(self.reg[1],lit(31))
            self.eq(self.reg[2],self.crc if self.size.sample else lit(0))
            self.events.append("word")
        else:
            raise ValueError(f"uncertified frame callee {dest:#x}")
        self.clobber()

    def summarize_block(self,symbol,pc,code):
        if self.mode=="write_frame" and code[pc]==0xcb0002a8:
            return distance_branch(self,symbol,pc,code,self.src,self.op(self.out,"+",self.start),
                                   self.size,self.cap,self.start,self.src_len,False)
        return None

    def conjunction(self,xs):
        out=boolean(True)
        for x in xs:
            out=self.terms.both(out,x)
        return out

    def result(self,entry):
        self.trace(entry)
        require(self.sp==Stack(0) and all(self.reg.get(i)==v for i,v in self.saved.items()),
                "caller-saved frame was not restored")
        require(all(r<=33 for r in self.reg),"untracked vector clobber")
        ok=bool(self.ok.sample)
        self.eq(self.resize(self.reg[0],8),self.resize(lit(int(ok)),8))
        self.goals.append(self.ok.term if ok else self.terms.no(self.ok.term))
        if ok:
            self.eq(self.reg[1],self.used)
            positive=self.op(self.size,"!=",lit(0))
            self.goals.append(positive.term if self.size.sample else self.terms.no(positive.term))
            ordered=["header","word"]
            if self.size.sample:
                ordered.insert(0 if self.mode=="seal_frame" else 1,"crc")
            require(self.events==ordered,"incorrect frame side effects or ordering")
        else:
            require(not self.events,"failure changes output")
        return self.conjunction(self.branch_conditions), self.conjunction(self.goals)


def bind(image,core):
    fs=[(i,f) for i,f in enumerate(core["fns"]) if f["name"]["module"]=="frame"]
    relevant=[f for _,f in fs if f["name"]["name"] in ("seal_frame","write_frame","payload_start")]
    layouts=[t for t in core["types"] if t.get("Enum",{}).get("name",{}).get("name") in ("Layout","Option")]
    raw=json.dumps([relevant,layouts],sort_keys=True,separators=(",",":")).encode()
    require(hashlib.sha256(raw).hexdigest()=="80956acb7b3767b51d4cb2df8c4e1b2e98ff27e007e97717790410b31c45a80c",
            "frame Core implementation or layout has changed")
    entries=image.core_entries(core)
    fn={f["name"]["name"]:f"_mk_fn{i}" for i,f in fs}
    ids={f["name"]["name"]:entries[i][0] for i,f in fs}
    ids["crc"]=image.address("_mk_crc64_xz_copy")
    return fn,ids


def generate(image,entry,ids,name):
    terms=Terms()
    coverage=boolean(False)
    claims=boolean(True)
    seen=set()
    paths=set()
    samples=[Sample(), Sample(length=40),Sample(length=0),Sample(length=120),Sample(cap=20),
             Sample(length=125829120,cap=134217728,src=134217728),Sample(schema=9),
             Sample(src=3),Sample(length=80,src=100),Sample(align=3),Sample(align=3,length=100000000)]
    for s in samples:
        path=PathProof(image,ids,terms,name,s)
        selected, holds=path.result(entry)
        seen.update(path.seen)
        paths.add(selected)
        coverage=terms.either(coverage,selected)
        claims=terms.both(claims,terms.either(terms.no(selected),holds))
    sat=terms.either(terms.no(path.conjunction(x.term for x in path.domain)),terms.both(claims,coverage))
    tactic="bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})"
    proof=terms.theorem("frame",sat,tactic)
    return proof,len(seen),len(paths)


def mutation_controls(image,entry,ids,name):
    addr,code=image.symbol(entry)
    words=struct.unpack(f"<{len(code)//4}I",code)
    cases=[(0xca080069,1<<5,Sample()),  # power-of-two predicate
           (0x528003e1,1<<5,Sample()),  # checksum slot
           (0x52800020,1<<5,Sample()),  # Some tag
           (0x910043e0,1<<10,Sample()),  # stack descriptor passed to a callee
           (0x52800508,1<<5,Sample())]  # unpadded header width
    class Mutant:
        def __init__(self,data):
            self.data=data
        def symbol(self,symbol):
            require(symbol==entry,"unexpected mutant function")
            return addr,self.data
    for word,flip,sample in cases:
        i=words.index(word)
        changed=bytearray(code)
        struct.pack_into("<I",changed,4*i,word^flip)
        try:
            PathProof(Mutant(changed),ids,Terms(),name,sample).result(entry)
        except (ValueError,KeyError):
            continue
        raise ValueError(f"{name} mutation survived at {i}")
    return len(cases)

def verify(image,fn,ids,name,out):
    source,count,paths=generate(image,fn[name],ids,name)
    if name=="write_frame":
        audit_module(out,"SliceDistance")
    verify_obligation(out,"FrameWriteCandidate","frame",source)
    return {"name":"frame::"+name,"reachable_words":count,"exhaustive_paths":paths,
            "mutation_checks":mutation_controls(image,fn[name],ids,name),
            "domain":"valid Darwin Option and disjoint slice ABI; all layouts, alignments, lengths and capacities",
            "assumes":["frame::write_word","frame::write_header","_mk_crc64_xz_copy"]}


def run(image,core,out):
    fn,ids=bind(image,core)
    return [verify(image,fn,ids,name,Path(out)/name) for name in ("seal_frame","write_frame")]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("image",type=Path)
    p.add_argument("core",type=Path)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--entry",choices=["seal_frame","write_frame"],required=True)
    a=p.parse_args()
    image=Image(a.image)
    fn,ids=bind(image,json.loads(a.core.read_bytes()))
    print(json.dumps(verify(image,fn,ids,a.entry,a.output),sort_keys=True))
