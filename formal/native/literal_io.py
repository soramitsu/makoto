"""Prove the public native literal formatter and parser, including failure atomicity."""
import argparse
from dataclasses import dataclass
from core_binding import binding_digest
import json
from pathlib import Path
import struct

from core_expr import Terms, boolean
from flow import linkage, signed
from frame_kernel import audit_module, padding, verify as verify_obligation
from slice_distance import branch as distance_branch
from frame_read import Reader
from header_write import Descriptor
from macho import Image, require
from prepared_frame import MASK, Stack, Word, lit


@dataclass(frozen=True)
class Sample:
    cap:int=24
    tag:int=2
    body:int=3
    tag_utf:int=1
    body_utf:int=1
    tag_match:int=1
    colon:int=58
    sharp:int=35
    mismatch:int=-1


class Literal(Reader):
    def __init__(self,image,ids,imports,terms,name,s):
        self.image,self.ids,self.imports,self.terms,self.name=image,ids,imports,terms,name
        self.nested_symbols=(ids["cache"],) if name=="format" else ()
        self.stack,self.result_bytes={},{}
        self.sp=Stack(0)
        self.guards,self.goals,self.returns,self.events=[],[],[],[]
        self.seen=set()
        self.c=self.z=None
        def var(n,v,b=64):
            return Word(terms.var(n,b),v)
        self.dst=var("result",0x11000)
        self.out,self.tag,self.body=var("out",0x20000),var("tag",0x30000),var("body",0x40000)
        self.od,self.td,self.bd=var("od",0x5000),var("td",0x6000),var("bd",0x7000)
        self.cap,self.t,self.b=var("cap",s.cap),var("tagLen",s.tag),var("bodyLen",s.body)
        self.utf1,self.utf2,self.match=var("utf1",s.tag_utf),var("utf2",s.body_utf),var("tagMatch",s.tag_match)
        self.crc=self.resize(var("crc16",0x1fea,16),64)
        self.reg={i:object() for i in range(18,31)}
        self.saved=dict(self.reg)
        op=self.op
        self.domain=[op(x,"<=",lit(1)) for x in (self.utf1,self.utf2,self.match)]
        self.start=op(self.t,"+",lit(1))
        self.end=op(self.start,"+",self.b) if name=="format" else op(self.cap,"-",lit(5))
        self.used=op(self.end,"+",lit(5))
        self.digits=[]
        for i in range(4):
            n=op(op(self.crc,">>>",lit(12-4*i)),"&&&",lit(15))
            self.digits.append(self.choose(op(n,"<",lit(10)),op(n,"+",lit(48)),op(n,"+",lit(55))))
        if name=="format":
            self.reg.update({0:self.od,1:self.td,2:self.bd})
            ok=[op(lit(6),"<=",self.cap),op(self.t,"<=",op(self.cap,"-",lit(6))),
                op(self.b,"<=",op(op(self.cap,"-",lit(6)),"-",self.t)),
                op(self.utf1,"==",lit(1)),op(self.utf2,"==",lit(1))]
            for p,n in ((self.tag,self.t),(self.body,self.b)):
                ordered=op(op(op(self.out,"+",self.cap),"<=",p),"||",op(op(p,"+",n),"<=",self.out))
                empty=op(op(self.cap,"==",lit(0)),"||",op(n,"==",lit(0)))
                self.domain.append(op(empty,"||",ordered))
        else:
            self.reg.update({0:self.td,1:self.od,8:self.dst})
            self.colon=var("colon",s.colon,8)
            self.sharp=var("sharp",s.sharp,8)
            self.suffix=[var(f"suffix{i}",d.sample^(i==s.mismatch),8) for i,d in enumerate(self.digits)]
            ok=[op(lit(7),"<=",self.cap),op(self.t,"<=",op(self.cap,"-",lit(7))),
                op(self.resize(self.colon,64),"==",lit(58)), op(self.resize(self.sharp,64),"==",lit(35)),
                op(op(self.match,"==",lit(1)),"||",op(self.t,"==",lit(0))),op(self.utf1,"==",lit(1))]
            ok.extend(op(self.resize(v,64),"==",d) for v,d in zip(self.suffix,self.digits))
        for p,n in [(self.out,self.cap),(self.tag,self.t),(self.body,self.b)]:
            self.domain.append(op(p,"<=",op(lit(MASK),"-",n)))
        self.ok=ok[0]
        for c in ok[1:]: self.ok=op(self.ok,"&&",c)

    def access(self,addr,size,value=None):
        if isinstance(addr,Stack):
            if isinstance(value,Descriptor):
                return super().access(addr,size,value)
            from prepared_frame import FramePath
            return FramePath.access(self,addr,size,value)
        if value is not None:
            if self.name=="parse":
                return super().access(addr,size,value)
            require(size==1,"unexpected literal public store width")
            self.events.append(("store",addr,self.resize(value,8)))
            return
        op=self.op
        for base,p,n in ((self.od,self.out,self.cap),(self.td,self.tag,self.t),(self.bd,self.body,self.b)):
            for off,width,data in ((0,16,Descriptor(p,n)),(0,8,p),(8,8,n)):
                target=op(base,"+",lit(off))
                if addr.sample==target.sample and size==width:
                    self.eq(addr,target)
                    return data
        require(self.name=="parse" and size==1,"read outside checked descriptor")
        for off,byte in [(self.t,self.colon),(self.end,self.sharp)] + [
                (op(self.end,"+",lit(1+i)),v) for i,v in enumerate(self.suffix)]:
            if addr.sample==self.out.sample+off.sample:
                self.eq(addr,op(self.out,"+",off))
                self.goals.append(op(off,"<",self.cap).term)
                return self.resize(byte,64)
        raise ValueError("unclassified candidate read")

    def call(self,dest):
        if self.imports.get(dest)=="_memcpy" and self.name=="format":
            self.events.append(("copy",self.reg[0],self.reg[1],self.reg[2]))
            self.clobber()
        elif dest==self.ids["utf"]:
            slot=self.reg[0]
            require(isinstance(slot,Stack),"UTF-8 helper needs slice descriptor")
            actual=self.access(slot,8)
            if self.name=="parse":
                base,cap,n,valid=self.out,self.cap,self.end,self.utf1
            elif actual.sample==self.tag.sample:
                base,cap,n,valid=self.tag,self.t,self.t,self.utf1
            else:
                base,cap,n,valid=self.body,self.b,self.b,self.utf2
            self.descriptor(0,base,cap); self.eq(self.reg[1],lit(0)); self.eq(self.reg[2],n)
            self.goals.append(self.op(n,"<=",cap).term)
            self.clobber(); self.reg[0]=valid
        elif dest==self.ids["crc"]:
            self.descriptor(0,self.out,self.cap);self.eq(self.reg[1],self.end)
            self.goals.append(self.op(self.end,"<=",self.cap).term)
            self.events.append(("crc",));self.clobber();self.reg[0]=self.crc
        else:
            raise ValueError(f"unexpected literal helper {dest:#x}")

    def summarize_block(self,symbol,pc,code):
        if self.name=="format" and code[pc] in (0xeb01029f,0xeb01001f):
            # The first CMP at each memcpy dispatch precedes SUB/SUBS/CSEL.
            # There are other address comparisons in the slow overlap branch.
            if pc+2<len(code) and code[pc+1]&0xff00001f==0x54000000:
                first=code[pc]==0xeb01029f
                off=lit(0) if first else self.start
                src,size=(self.tag,self.t) if first else (self.body,self.b)
                return distance_branch(self,symbol,pc,code,src,self.op(self.out,"+",off),size,
                                       self.cap,off,size,True)
        if self.name=="format" and code[pc]==0x9ad7092a:
            # The native code speculatively computes the wrapped final index:
            # UDIV; MSUB; CMP; CSEL. The prefix-fit guard implies index < cap.
            require(code[pc:pc+4]==[0x9ad7092a,0x9b17a54a,0xeb17013f,0x9a8a3129],
                    "wrong final digit index selection")
            index,capacity=self.reg[9],self.reg[23]
            self.goals.append(self.op(index,"<",capacity).term)
            self.reg[10]=index
            self.c=self.z=Word(boolean(False),0)
            self.seen.update((symbol,j) for j in range(pc,pc+4))
            return pc+4
        if self.name!="parse" or code[pc] not in (0x3840156c,0x3840154c):
            return None
        pointer=code[pc]>>5&31
        count=10 if pointer==11 else 11
        # Compare candidate/tag bytes in order; increment both pointers,
        # quit on first mismatch or when the remaining u64 count reaches zero.
        require(code[pc+1:pc+3]==[0x3840152d,0x6b0d019f] and code[pc+3]&0xff00001f==0x54000001 and
                code[pc+4]==(0xf1000400|count<<5|count) and code[pc+5]&0xff00001f==0x54000001 and
                pc+5+signed(code[pc+5]>>5&0x7ffff,19)==pc,"wrong tag equality loop")
        self.eq(self.reg[count],self.t);self.eq(self.reg[pointer],self.out);self.eq(self.reg[9],self.tag)
        self.goals.extend((self.op(self.t,"!=",lit(0)).term,self.op(self.t,"<=",self.cap).term))
        self.seen.update((symbol,i) for i in range(pc,pc+6))
        for r in (9,10,11,12,13): self.reg.pop(r,None)
        self.c=self.z=None
        return pc+6 if self.branch(self.op(self.match,"==",lit(1))) else pc+3+signed(code[pc+3]>>5&0x7ffff,19)

    def result(self,entry):
        self.trace(entry)
        require(self.sp==Stack(0) and all(self.reg.get(i)==v for i,v in self.saved.items()),
                "literal routine did not restore caller frame")
        require(all(r<=33 for r in self.reg),"unexpected vector change")
        ok=bool(self.ok.sample)
        self.goals.append(self.ok.term if ok else self.terms.no(self.ok.term))
        if self.name=="format":
            self.eq(self.resize(self.reg[0],8),self.resize(lit(ok),8))
            if ok:
                self.eq(self.reg[1],self.used)
                effects=iter(self.events)
                def store(offset,value):
                    tag,address,data=next(effects)
                    require(tag=="store","missing literal byte store")
                    self.eq(address,self.op(self.out,"+",offset))
                    self.eq(data,self.resize(value,8))
                def copy(offset,src,n):
                    self.goals.append(self.op(n,"!=" if n.sample else "==",lit(0)).term)
                    if not n.sample: return
                    tag,addr,from_addr,length=next(effects)
                    require(tag=="copy","missing positive literal copy")
                    self.eq(addr,self.op(self.out,"+",offset));self.eq(from_addr,src);self.eq(length,n)
                copy(lit(0),self.tag,self.t);store(self.t,lit(58));copy(self.start,self.body,self.b)
                require(next(effects)==("crc",),"CRC must cover the complete assembled prefix")
                store(self.end,lit(35))
                for i,digit in enumerate(self.digits): store(self.op(self.end,"+",lit(i+1)),digit)
                require(next(effects,None) is None,"unaccounted literal write")
            else:
                require(not self.events,"literal failure changed output")
        else:
            require(set(self.result_bytes)==set(range(24)),"partial Span return")
            for i,val in enumerate([lit(1),self.start,self.end] if ok else [lit(0)]*3):
                for j in range(8):
                    self.eq(self.result_bytes[8*i+j],self.resize(self.op(val,">>>",lit(8*j)),8))
            require(all(e==("crc",) for e in self.events),"parser modifies public memory")
        def conj(xs):
            total=boolean(True)
            for item in xs: total=self.terms.both(total,item)
            return total
        return conj(self.guards),conj(self.goals),conj(c.term for c in self.domain)


def formatter_cache(core):
    index, = [i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module":"literal","name":"format"}]
    return f"_mk_reuse_fn{index}"


def bind(image,core):
    fs=[(i,f) for i,f in enumerate(core["fns"])]
    relevant=[f for _,f in fs if f["name"]["module"]=="literal" and f["name"]["name"] in ("parse","format","digit")]
    types=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in ("Span","Option")
                                            for k in ("Enum","Struct"))]
    require(binding_digest(core, [relevant, types]) == "0ce90e3cb345ab530e4b91d85c9b485874c54bf0bb0949b393a5caf3c79f2625",
            "Core literal codec or ABI changed")
    entries=image.core_entries(core)
    ids={(f["name"]["module"],f["name"]["name"]):i for i,f in fs}
    fun={n:f"_mk_fn{ids['literal',n]}" for n in ("parse","format")}
    return fun,{"cache":formatter_cache(core),"utf":entries[ids["simdutf8","valid_utf8"]][0],"crc":entries[ids["literal","prefix_crc"]][0]}


def generate(image,entry,ids,imports,name):
    terms=Terms()
    all_paths=boolean(False)
    all_good=boolean(True)
    seen=set()
    paths=set()
    if name=="format":
        samples=[Sample(),Sample(cap=3),Sample(cap=7),Sample(cap=9),Sample(tag_utf=0),Sample(body_utf=0),
                 Sample(tag=0),Sample(body=0),Sample(tag=0,body=0)]
    else:
        samples=[Sample(),Sample(cap=4),Sample(cap=7),Sample(colon=0),Sample(sharp=0)]
        for t in (0,2):
            samples += [Sample(tag=t,mismatch=i) for i in (-1,0,1,2,3)]
            samples += [Sample(tag=t,tag_match=0),Sample(tag=t,tag_utf=0)]
    for s in samples:
        path=Literal(image,ids,imports,terms,name,s)
        selected,holds,domain=path.result(entry)
        seen.update(path.seen);paths.add(selected)
        all_paths=terms.either(all_paths,selected)
        all_good=terms.both(all_good,terms.either(terms.no(selected),holds))
    sat=terms.either(terms.no(domain),terms.both(all_good,all_paths))
    tactic="bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})"
    return terms.theorem("literalCase",sat,tactic),len(seen),len(paths)


def mutation_controls(image,entry,ids,imports,name):
    if name=="parse":
        cases=[(entry,0x7100e95f,1<<10),(entry,0x3840156c,1<<5),
               (entry,0x54000781,1),(entry,0x385fc12a,1<<12),
               (entry,0x321c056b,1<<10),(entry,0xa900cea8,1<<10)]
    else:
        helper=ids["cache"]
        cases=[(entry,0xb81fc3bf,1<<12),(helper,0x52800748,1<<5),(helper,0x52800468,1<<5),
               (helper,0x910006d8,1<<10),(helper,0xd3482d0a,1<<10),(helper,0x91001661,1<<10)]
    if name=="parse" and 0x3840154c in struct.unpack(f"<{len(image.symbol(entry)[1])//4}I",image.symbol(entry)[1]):
        cases[1:3]=[(entry,0x3840154c,1<<5),(entry,0x54000741,1)]
    if name=="format":
        body=image.symbol(helper)[1]
        if 0x9ad7092a in struct.unpack(f"<{len(body)//4}I",body):
            cases[2]=(helper,0x52800469,1<<5)
            cases.append((helper,0x9a8a3129,1<<12))
    for target,word,flip in cases:
        addr,body=image.symbol(target)
        words=struct.unpack(f"<{len(body)//4}I",body)
        off=words.index(word)
        data=bytearray(body)
        struct.pack_into("<I",data,4*off,word^flip)
        class Changed:
            def symbol(self,k):
                return (addr,data) if k==target else image.symbol(k)
            def address(self,k): return image.address(k)
        try:
            Literal(Changed(),ids,imports,Terms(),name,Sample()).result(entry)
        except (ValueError,KeyError,IndexError):
            continue
        raise ValueError(f"literal {name} mutation survived at {target}+{off*4:#x}")
    return len(cases)


def verify(image,entry,ids,imports,name,folder):
    src,insns,paths=generate(image,entry,ids,imports,name)
    if name=="parse":
        padding(Path(folder)/"tag")
    else:
        audit_module(folder,"SliceDistance")
    verify_obligation(folder,"LiteralCandidate","literalCase",src)
    return {"name":"literal::"+name,"reachable_words":insns,"exhaustive_paths":paths,
            "mutation_checks":mutation_controls(image,entry,ids,imports,name),
            "domain":"valid Darwin slice/Option ABI, disjoint output loan, all lengths and bytes",
            "assumes":["simdutf8::valid_utf8","literal::prefix_crc"]+(["Darwin memcpy"] if name=="format" else [])}


def run(image,core,out):
    names,ids=bind(image,core)
    imports,_=linkage(image)
    return [verify(image,names[n],ids,imports,n,Path(out)/n) for n in ("parse","format")]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("image",type=Path)
    p.add_argument("core",type=Path)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--entry",choices=["format","parse"],required=True)
    a=p.parse_args(); image=Image(a.image)
    names,ids=bind(image,json.loads(a.core.read_bytes()));imports,_=linkage(image)
    print(json.dumps(verify(image,names[a.entry],ids,imports,a.entry,a.output),sort_keys=True))
