"""Refine the collection iterators, bounded field spans and count openers.

The interpreter tracks symbolic data bytes, stack and result objects. Class
selectors abstract only comparisons between unknown u64s; independent Lean
lemmas establish the guard partitions, shift/division correspondence and
checked arithmetic for every valid span. Call results are bound to the linked
get_prefix or already-verified get_span and to the exact passed arguments.
"""
from dataclasses import dataclass
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import subprocess

from crc16 import require, signed
from length_read import wrapper
from utf8 import Routine

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Ptr:
    area: str
    off: int = 0

    def plus(self,n):
        return Ptr(self.area,self.off+n)


def bytes_of(v,n):
    if isinstance(v,int):
        return list(v.to_bytes(n,"little"))
    return [(v,i) for i in range(n)]


def value_of(bs):
    if all(isinstance(b,int) for b in bs):
        return int.from_bytes(bytes(bs),"little")
    require(isinstance(bs[0],tuple) and bytes_of(bs[0][0],len(bs))==bs,"read mixed symbolic words")
    return bs[0][0]


def option(*fields):
    return bytes_of(1,8)+sum((bytes_of(v,8) for v in fields),[])


class State:
    def __init__(self,kind,layout,map_,ok,second,too_many,zero,at_end,left):
        self.kind=kind
        self.layout=layout
        self.map=map_
        self.ok=ok
        self.second=second
        self.rel=too_many
        self.zero=zero
        self.at_end=at_end
        self.left=left # unsigned 0, 1 or >= 2, retained as an arbitrary word
        self.iterator=kind in ("next_entry","next_element")
        self.span=kind=="get_span"
        self.count=0
        self.frame=0
        self.mem={}
        self.sizes={"desc":16,"it":40,"out":(40 if kind=="next_entry" else 24)
                    if self.iterator or self.span else 48}
        self.saved={i:f"saved{i}" for i in range(19,31)}
        self.x={0:Ptr("desc"),1:"pos",2:"end",3:layout,4:map_,8:Ptr("out"),31:0,**self.saved}
        if self.iterator:
            self.x[1]=Ptr("it")
        if self.span:
            self.x[3]=map_ # get_span receives varint, not layout
        self.q={}
        self.init("desc",bytes_of("base",8)+bytes_of("len",8))
        self.original_it=bytes_of(layout,8)+bytes_of("pos",8)+bytes_of("end",8)+bytes_of("left",8)+bytes_of(map_,8)
        self.init("it",self.original_it)
        self.pointers=[("pos","next","last")] if not self.iterator else [
            ("pos","firstStart","firstEnd"),("firstEnd","secondStart","secondEnd")]
        self.cmp=None

    def init(self,area,data):
        for i,b in enumerate(data):
            self.mem[area,i]=b

    def read(self,p,n):
        self.range(p,n)
        return [self.mem[p.area,p.off+i] for i in range(n)]

    def range(self,p,n):
        require(isinstance(p,Ptr),"unproven pointer dereference")
        if p.area=="stack":
            require(-self.frame<=p.off and p.off+n<=0,"stack access outside allocated frame")
        else:
            require(0<=p.off and p.off+n<=self.sizes[p.area],"access exceeds object")

    def store(self,p,bs):
        self.range(p,len(bs))
        require(p.area in ("stack","out") or p.area=="it" and self.iterator,"write through immutable loan")
        for i,b in enumerate(bs):
            self.mem[p.area,p.off+i]=b

    def ptr(self,i):
        return Ptr("stack",-self.frame) if i==31 else self.x[i]

    def order(self,a,b):
        if isinstance(a,int) and isinstance(b,int):
            return (a>b)-(a<b)
        if (a,b)==("end","next"):
            return 0 if self.at_end else 1  # established by get_prefix
        if a=="count" and b==("limit",self.stride_shift()):
            return self.rel
        if (a,b)==("count","room") and self.span:
            return self.rel
        if b=="end" and a in ("firstEnd","secondEnd"):
            return 0 if self.at_end else -1 # established by get_span
        if (a,b)==("left",1):
            return self.left-1
        if (a,b)==("left",0):
            return min(self.left,1)
        if (a,b)==("count",0):
            return int(not self.zero)
        if a==b:
            return 0
        raise ValueError(f"uninterpreted comparison {a}, {b}")

    def stride_shift(self):
        return (3 if self.layout==0 else 0)+int(self.map)

    def cc(self,cc):
        require(self.cmp is not None,"uninitialized condition flags")
        c=self.cmp
        return {0:c==0,1:c!=0,2:c>=0,3:c<0,8:c>0,9:c<=0}[cc]

    def callee(self):
        p=self.x[8]
        require(p.area=="stack" and self.read(self.x[0],16)==self.read(Ptr("desc"),16),"wrong slice or result")
        start,first,last=self.pointers[self.count]
        varint=self.map if self.span else (self.layout!=0 if self.iterator else self.layout==2)
        require((self.x[1],self.x[2],self.x[3])==(start,"end",varint),"incorrect call arguments")
        ok=self.ok if self.count==0 else self.second
        if self.iterator:
            data=option(first,last)
        else:
            data=option("count","next")
        # A None callee constrains only the tag; any accidental read of a
        # payload or padding byte on failure remains observable here.
        if not ok:
            data=[0]+[("poison",i) for i in range(1,24)]
        self.store(p,data)
        self.count+=1
        self.x={i:v for i,v in self.x.items() if 19<=i<=29 or i==31}
        self.x[30]="continuation"
        self.q={}
        self.cmp=None

    def branch_link(self,address,target):
        require(address==target,"unexpected call target")
        self.callee()

    def add(self,a,imm):
        require(isinstance(a,Ptr) and a.area=="stack","unexpected ADD immediate operand")
        return a.plus(imm)

    def extra(self,w):
        return False

    def exec(self,r,target):
        pc=0
        for _ in range(112):
            w=r.get(pc)
            d,n,m=w&31,w>>5&31,w>>16&31
            pair=w>>10&31
            if w&0xffc003ff in (0xd10003ff,0x910003ff):
                amount=w>>10&4095
                if w>>30&1:
                    require(self.frame==0 and amount%16==0,"invalid frame allocation")
                    self.frame=amount
                else:
                    require(self.frame==amount,"incorrect SP restoration")
                    self.frame=0
            elif w&0xffc00000==0x91000000:
                require(d!=31,"unexpected stack adjustment")
                self.x[d]=self.add(self.ptr(n),w>>10&4095)
            elif w&0xffe0ffe0 in (0xaa0003e0,0x2a0003e0):
                val=self.x[m]
                if w>>31==0:
                    require(isinstance(val,int) and 0<=val<2**32,"unmodeled 32-bit MOV")
                self.x[d]=val
            elif w&0x7fe00000==0x52800000:
                require(w>>31 or ((w>>21&3)<2),"invalid narrow MOVZ")
                self.x[d]=(w>>5&65535)<<(16*(w>>21&3))
            elif w&0xffc00000 in (0xa9000000,0xa9400000,0xad000000):
                vec=(w>>26)&1
                sz=16 if vec else 8
                p=self.ptr(n).plus(sz*signed(w>>15&127,7))
                if w>>22&1:
                    for j,reg in enumerate((d,pair)):
                        self.x[reg]=value_of(self.read(p.plus(j*sz),sz))
                else:
                    bs=(self.q[d]+self.q[pair]) if vec else bytes_of(self.x[d],sz)+bytes_of(self.x[pair],sz)
                    self.store(p,bs)
            elif w&0xffc00000 in (0xf9400000,0xf9000000,0xb9400000,0xb9000000,0x39400000,0x39000000,
                                    0x3dc00000,0x3d800000) or w&0xffe00c00 in (0xb8400000,0xb8000000,
                                                                            0x3cc00000,0x3c800000):
                vec=(w>>26)&1
                sz=16 if vec else 1<<(w>>30)
                offset=(w>>10&4095)*sz if w>>24&1 else signed(w>>12&511,9)
                p=self.ptr(n).plus(offset)
                if w>>22&1:
                    bs=self.read(p,sz)
                    if vec:
                        self.q[d]=bs
                    else:
                        self.x[d]=value_of(bs)
                else:
                    self.store(p,self.q[d] if vec else bytes_of(self.x[d],sz))
            elif w==0x6f00e400:
                self.q[0]=[0]*16
            elif w&0xffc00000 in (0xf1000000,0x71000000):
                imm=w>>10&4095
                self.cmp=self.order(self.x[n],imm)
                if d!=31:
                    require((self.x[n],imm)==("left",1) and self.left!=0,"unguarded count decrement")
                    self.x[d]="left-1"
            elif w&0xffe0fc00==0xeb000000:
                self.cmp=self.order(self.x[n],self.x[m])
                if d!=31:
                    require((self.x[n],self.x[m])==("end","next") and self.cmp>=0,"invalid subtraction")
                    self.x[d]="room"
            elif w&0xffe0fc00==0xab000000:
                require((self.x[n],self.x[m])==("next","count") and self.rel<=0,"unsafe span sum")
                self.x[d]="last"
                self.cmp=-1 # No carry. Following B.HS tests C, never Z.
                require(r.get(pc+4)&0xff00001f==0x54000002,"unmodeled ADDS flag")
            elif w&0xffff0fe0==0x1a9f07e0:
                self.x[d]=int(not self.cc(w>>12&15))
            elif w & 0x7fe00c00 in (0x1a800000,0x1a800400):
                if self.cc(w>>12&15):
                    value=self.x[n]
                else:
                    value=self.x[m]
                    if w>>10&1:
                        require(isinstance(value,int),"unclassified CSINC")
                        value+=1
                if w>>31==0:
                    require(isinstance(value,int) and 0<=value<2**32,"unclassified narrow select")
                self.x[d]=value
            elif w&0xffe0fc00==0x9ac02400:
                require(self.x[n]=="room" and isinstance(self.x[m],int),"wrong remaining space")
                self.x[d]=("limit",self.x[m]%64)
            elif w&0xff000010==0x54000000:
                if self.cc(w&15):
                    pc+=4*signed(w>>5&0x7ffff,19)
                    continue
            elif w&0x7e000000==0x36000000:
                require(isinstance(self.x[d],int),"unclassified TBZ argument")
                bit=((w>>31)<<5)+(w>>19&31)
                if bool(self.x[d]>>bit&1)==bool(w>>24&1):
                    pc+=4*signed(w>>5&0x3fff,14)
                    continue
            elif w&0x7e000000==0x34000000:
                if w>>31==0:
                    require(isinstance(self.x[d],int),"truncated symbolic CBZ")
                if (self.order(self.x[d],0)!=0)==bool(w>>24&1):
                    pc+=4*signed(w>>5&0x7ffff,19)
                    continue
            elif w>>26==0b100101:
                self.branch_link(r.base+pc+4*signed(w&0x3ffffff,26),target)
            elif w>>26==0b000101:
                pc+=4*signed(w&0x3ffffff,26)
                continue
            elif w==0xd65f03c0:
                require(self.frame==0 and all(self.x.get(j)==v for j,v in self.saved.items()),"incorrect ABI")
                return
            elif not self.extra(w):
                raise ValueError(f"uninterpreted {self.kind} word {w:08x} at {pc:x}")
            require(self.x[31]==0 and 18 not in self.x,"attempt to overwrite XZR or reserved X18")
            pc+=4
        raise ValueError("cycle in collection operation")

    def verify(self):
        if self.iterator:
            can=self.map==(self.kind=="next_entry") and self.left>0
            calls=int(can)+int(can and self.ok and self.kind=="next_entry")
            ok=can and self.ok and (self.second or self.kind=="next_element") and (self.at_end==(self.left==1))
            elems=["firstStart","firstEnd"]
            if self.kind=="next_entry":
                elems+=["secondStart","secondEnd"]
            expected=option(*elems) if ok else [0]*self.sizes["out"]
            it=self.original_it.copy()
            if ok:
                it[8:16]=bytes_of(elems[-1],8)
                it[24:32]=bytes_of("left-1",8)
            require(self.read(Ptr("it"),40)==it and self.count==calls,"iterator state or number of calls")
        else:
            ok=self.ok and self.rel<=0 and (self.span or not self.zero or self.at_end)
            fields=["next","last"] if self.span else [self.layout,"next","end","count",self.map]
            expected=option(*fields) if ok else [0]*self.sizes["out"]
            require(self.count==1,"count/span decoder skipped or repeated")
        require(self.read(Ptr("out"),len(expected))==expected,"incorrect returned fields/padding")


def run(img,core,out):
    mods={"collections":{"open_entries","open_map","open_sequence","next_element","next_entry","can_advance"},
          "payload":{"get_span","read_field","read_bytes","read_length","read_count"}}
    fns=[f for f in core["fns"] if f["name"]["name"] in mods.get(f["name"]["module"],set())]
    types=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
                                            ("Entries","Entry","Span","Word","Layout","Option") for k in ("Struct","Enum"))]
    raw=json.dumps([fns,types],sort_keys=True,separators=(",",":")).encode()
    require(hashlib.sha256(raw).hexdigest()=="af84c252cca911141b792f9ef6b729e3d14f4c2cc26c8cce3731ae52f447f778",
            "Core collection operations or data types changed")
    entries=img.core_entries(core)
    ids={f["name"]["name"]:i for i,f in enumerate(core["fns"]) if f["name"]["module"] in mods}
    res={}
    kernels=[]
    for name in ("get_span","read_field","read_bytes","open_entries","open_map","open_sequence","next_element","next_entry"):
        r=Routine(*entries[ids[name]])
        mod="payload" if name in mods["payload"] else "collections"
        if name in ("read_bytes","read_field"):
            wrapper(r,entries[ids["get_span"]][0],name=="read_bytes")
        else:
            next_=name.startswith("next_")
            span=name=="get_span"
            maps=(0,) if name=="open_sequence" else (1,) if name=="open_map" else (0,1)
            target=entries[ids["get_span" if next_ else "get_prefix"]][0]
            axes=(range(1 if span else 3),maps,(0,1),(0,1) if next_ else (0,),
                  (0,) if next_ else (-1,0,1),(0,) if next_ or span else (0,1),
                  (0,1),(0,1,2) if next_ else (0,))
            records=[]
            for args in product(*axes):
                s=State(name,*args)
                s.exec(r,target)
                s.verify()
                records.append(s.read(Ptr("out"),1)[0]+2*s.count)
            kernels.append(kernel(name,axes,records))
        res[mod+"::"+name]=len(r.seen)
    prove(out,kernels)
    return res


def kernel(name,axes,records):
    labels = ("layout","mapIdx","ok","second","rel","zero","atEnd","left")
    args = " ".join(f"({label} : Fin {len(axis)})" for label,axis in zip(labels,axes))
    index = "layout.val"
    for axis,label in zip(axes[1:],labels[1:]):
        index = f"(({index})*{len(axis)}+{label}.val)"
    kind = ["get_span","open_entries","open_map","open_sequence","next_element","next_entry"].index(name)
    map_expr = f"mapIdx.val={axes[1].index(1)}" if 1 in axes[1] else "False"
    return f"""def {name}Records : Array Nat := #{records}
theorem {name}_states : ∀ {args},
    {name}Records[{index}]! = transition {kind} (decide ({map_expr})) (ok.val==1)
      (second.val==1) (rel.val==2) (zero.val==1) (atEnd.val==1) left.val := by decide +kernel
"""


def prove(out,kernels):
    out=Path(out).resolve()
    out.mkdir(exist_ok=True,parents=True)
    formal=HERE.parent/"lean"
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(formal/".lake/build/lib/lean")]))
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(HERE),"-o",str(out/"Collections.olean"),
                    str(HERE/"Collections.lean")],cwd=formal,env=env,check=True)
    src=out/"CollectionCases.lean"
    src.write_text("import Collections\nopen Norito.Native.Collections\nset_option maxHeartbeats 4000000\n" +
                   "\n".join(kernels))
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(out),"-o",str(src.with_suffix(".olean")),
                    str(src)],cwd=formal,env=env,check=True)
    subprocess.run(["lake","env","leanchecker","CollectionCases"],cwd=formal,env=env,check=True)
