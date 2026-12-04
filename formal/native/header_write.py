"""Verify the linked frame::write_header on every source-valid disjoint slice.

The ARM64 executor emits universal bitvector obligations for every reached guard
and store. Calls consume the checked write_word or Darwin bzero contract.
"""
from dataclasses import dataclass
import json
from pathlib import Path

from core_binding import binding_digest
from core_expr import Terms, boolean
from frame_kernel import verify as verify_obligation
from flow import linkage, signed
from macho import require
from prepared_frame import MASK, FramePath, Stack, Word, lit


@dataclass(frozen=True)
class Descriptor:
    base: Word
    size: Word


class Header(FramePath):
    nested_symbols = ()

    def __init__(self, image, callee, imports, padded):
        self.image = image
        self.callee = callee
        self.imports = imports
        self.padded = padded
        self.terms = Terms()
        self.goals = []
        self.seen = set()
        self.stack = {}
        self.events = []
        self.returns = []
        self.c = self.z = None
        self.sp = Stack(0)

        def var(name, witness, width=64):
            return Word(self.terms.var(name, width), witness)

        self.desc = var("outDesc", 0x5000)
        self.schema_desc = var("schemaDesc", 0x6000)
        self.out = var("out", 0x10000)
        self.schema = var("schema", 0x20000)
        self.schema_value = var("schemaBytes", 0x0102, 128)
        self.cap = var("capacity", 4096)
        self.layout = var("layout", 1)
        self.start = var("start", 64 if padded else 40)
        self.payload = var("payload", 123)
        self.reg = {i:object() for i in range(18,31)}
        self.saved = dict(self.reg)
        self.reg.update(enumerate([self.desc,self.schema_desc,self.layout,self.start,self.payload]))
        self.domain = [self.op(lit(40), "<=", self.start), self.op(self.start, "<=", self.cap),
                       self.op(self.out, "<=", self.op(lit(MASK), "-", self.cap)),
                       self.op(self.schema, "<=", lit(MASK-16)), self.op(self.layout,"<=",lit(2)),
                       self.op(self.payload,"<=",lit(67108864)),
                       self.op(self.start, ">" if padded else "==", lit(40))]
        self.domain.append(self.op(self.op(self.op(self.out,"+",self.cap),"<=",self.schema),"||",
                                   self.op(self.op(self.schema,"+",lit(16)),"<=",self.out)))

    def eq(self, a, b):
        if isinstance(a,Word) and isinstance(b,Word):
            require(a.sample == b.sample, "header witness disagrees with its contract")
        super().eq(a,b)

    def access(self,addr,size,value=None):
        if isinstance(addr,Stack):
            if isinstance(value,Descriptor):
                require(size==16,"wrong stack descriptor transfer")
                super().access(addr,8,value.base)
                super().access(Stack(addr.offset+8),8,value.size)
                return
            return super().access(addr,size,value)
        if value is not None:
            self.events.append(("store",addr,size,value))
            return
        descriptors = [(self.desc,16,Descriptor(self.out,self.cap)),
                       (self.schema_desc,8,self.schema),
                       (self.op(self.schema_desc,"+",lit(8)),8,lit(16)),
                       (self.schema,16,self.schema_value)]
        for expected,width,result in descriptors:
            if addr.sample==expected.sample and size==width:
                self.eq(addr,expected)
                return result
        raise ValueError("unexpected public header read")

    def call(self,dest):
        if dest==self.callee:
            desc=self.reg[0]
            require(isinstance(desc,Stack),"write_word needs the private descriptor")
            self.eq(self.access(desc,8),self.out)
            self.eq(self.access(Stack(desc.offset+8),8),self.cap)
            self.eq(self.reg[1],lit(23))
            self.eq(self.reg[2],self.payload)
            self.events.append(("word",))
        elif self.imports.get(dest)=="_bzero":
            self.eq(self.reg[0],self.op(self.out,"+",lit(40)))
            self.eq(self.reg[1],self.op(self.start,"-",lit(40)))
            self.events.append(("pad",))
        else:
            raise ValueError("uncertified header callee")
        self.clobber()

    def summarize_block(self,symbol,pc,code):
        w=code[pc]
        # STRB Wt, [Xn], #imm9 writes the old address, then advances the pointer.
        if w & 0xffe00c00 == 0x38000400:
            n,d=w>>5&31,w&31
            require(n!=31 and n!=d,"unexpected post-indexed header store")
            p=self.get(n)
            self.access(p,1,self.resize(self.resize(self.get(d),8),64))
            self.reg[n]=self.op(p,"+",lit(signed(w>>12&511,9)))
            self.seen.add((symbol,pc))
            return pc+1
        return super().summarize_block(symbol,pc,code)

    def select_layout(self,tag,yes):
        cond=self.op(self.layout,"==",lit(tag))
        return Word(self.terms.select(cond.term,lit(yes).term,lit(0).term),yes if cond.sample else 0)

    def claim(self,entry):
        self.trace(entry)
        require(self.sp==Stack(0) and all(self.reg.get(i)==v for i,v in self.saved.items()),
                "header writer did not restore the ABI")
        require(all(r<=32 for r in self.reg),"untracked vector write in header")
        self.eq(self.reg[0],lit(0))
        expected = [(i,1,lit(b)) for i,b in enumerate(b"NRT0\0")]
        expected += [(5,1,self.select_layout(2,1)),(6,16,self.schema_value),(22,1,lit(0))]
        events = iter(self.events)
        def store(offset,width,value):
            kind,addr,size,data = next(events)
            require(kind=="store" and size==width,"incorrect header store width")
            self.eq(addr,self.op(self.out,"+",lit(offset)))
            self.eq(self.resize(data,8*size),self.resize(value,8*size))
        for offset,size,value in expected:
            store(offset,size,value)
        require(next(events)==("word",),"missing little-endian length field")
        store(39,1,self.select_layout(1,2))
        if self.padded:
            require(next(events)==("pad",),"missing zero padding")
        require(next(events,None) is None,"unaccounted public write")
        goals,domain = boolean(True),boolean(True)
        for item in self.goals:
            goals=self.terms.both(goals,item)
        for item in self.domain:
            domain=self.terms.both(domain,item.term)
        return self.terms.theorem("header",self.terms.either(self.terms.no(domain),goals),
                                  "bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 180})")


def bind(image,core):
    fns=[(i,f) for i,f in enumerate(core["fns"]) if f["name"]["module"]=="frame" and
         f["name"]["name"] in ("write_word","write_header")]
    types=[t for t in core["types"] if t.get("Enum",{}).get("name",{}).get("name")=="Layout"]
    require(binding_digest(core, [[f for _, f in fns], types]) ==
            "76065cba72327e02518e32e520b9543fb0a948e317c01dadd57255ef5c4c91d2",
            "header Core source or layout changed; review the wire postcondition")
    entries=image.core_entries(core)
    ids={f["name"]["name"]:i for i,f in fns}
    entry=ids["write_header"]
    require(image.symbol(f"_mk_fn{entry}")==entries[entry],"header Core pointer mismatch")
    return f"_mk_fn{entry}",entries[ids["write_word"]][0]


def run(image,core,out):
    entry,callee=bind(image,core)
    imports,_=linkage(image)
    seen=set()
    for padded in (False,True):
        state=Header(image,callee,imports,padded)
        proof=state.claim(entry)
        seen.update(state.seen)
        folder=(Path(out)/("padded" if padded else "plain")).resolve()
        verify_obligation(folder,"HeaderCandidate","header",proof)
    return {"name":"frame::write_header","reachable_words":len(seen),
            "mutation_checks":mutations(image,core),
            "domain":"valid disjoint mutable out and 16-byte schema, 40 <= start <= capacity, payload <= 64 MiB",
            "assumes":["certified frame::write_word","Darwin bzero contract"]}


def mutations(image,core):
    import struct

    entry,callee=bind(image,core)
    imports,_=linkage(image)
    addr,code=image.symbol(entry)
    words=struct.unpack(f"<{len(code)//4}I",code)
    cases=[
        (0x528009ca,1<<5,False),  # magic N
        ((0x390016ca if 0x390016ca in words else 0x382a6aac),  # dense-layout field
         1<<10 if 0x390016ca in words else 1<<16,False),
        (0x3d800140,1<<10,False),  # schema copy offset
        (0x528002e1,1<<5,False),  # length field offset passed to write_word
        (0xd100a261,1<<10,True),  # size passed to bzero
        ((0xa9424ff4 if 0xa9424ff4 in words else 0xa9434ff4),1,True),  # callee-saved x20 restoration
    ]
    class Mutant:
        def __init__(self, data):
            self.data=data
        def symbol(self,name):
            require(name==entry,"unexpected nested function")
            return addr,self.data
    for word,flip,padded in cases:
        changed=bytearray(code)
        # There can be multiple return epilogues; the padded case takes the
        # first, immediately following the bzero call.
        idx=len(words)-1-words[::-1].index(word) if word==0x382a6aac else words.index(word)
        struct.pack_into("<I",changed,idx*4,word^flip)
        try:
            Header(Mutant(changed),callee,imports,padded).claim(entry)
        except (ValueError,KeyError):
            continue
        raise ValueError("header mutation survived")
    return len(cases)


if __name__=="__main__":
    import argparse
    from macho import Image
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image",type=Path)
    parser.add_argument("core",type=Path)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    print(json.dumps(run(Image(args.image),json.loads(args.core.read_bytes()),args.output),sort_keys=True))
