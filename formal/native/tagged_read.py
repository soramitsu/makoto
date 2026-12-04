"""Check the linked get_tagged, read_option and read_result against source cases."""
from core_binding import binding_digest
from itertools import product
from pathlib import Path
import os
import subprocess

from collection_calls import State, Ptr, bytes_of, option
from crc16 import require
from utf8 import Routine

HERE=Path(__file__).resolve().parent


class Tagged(State):
    def __init__(self,kind,layout,optional,first,bound,tag,ok):
        super().__init__(kind,layout,optional,ok,0,0,0,0,0)
        self.sizes["out"]=32
        self.first=first
        self.bound=bound
        self.tag=tag
        self.reads=0

    def add(self,a,imm):
        if a=="pos":
            require(imm==1 and self.first<0 and self.bound<=0,"unchecked tag cursor")
            return "afterTag"
        return super().add(a,imm)

    def order(self,a,b):
        if (a,b)==("pos","end"):
            return self.first
        if (a,b)==("end","len"):
            return self.bound
        return super().order(a,b)

    def extra(self,w):
        if w&0xffe0fc00==0x38606800:
            n,m,d=w>>5&31,w>>16&31,w&31
            require(self.x[n]=="base" and self.x[m]=="pos" and self.first<0 and self.bound<=0,
                    "tag byte load does not fit the immutable input")
            self.x[d]=self.tag
            self.reads+=1
        elif w==0x4e080c20:  # DUP.2D V0,X1
            self.q[0]=2*bytes_of(self.x[1],8)
        elif w==0x0e040d21:  # DUP.2S V1,W9 (zero upper half)
            self.q[1]=2*bytes_of(self.x[9],4)+[0]*8
        elif w==0x2f20a421:  # USHLL.2D V1,V1,#0
            self.q[1]=sum((self.q[1][j:j+4]+[0]*4 for j in (0,4)),[])
        elif w==0x4f7f5421:  # SHL.2D V1,V1,#63
            self.q[1]=sum((bytes_of((self.q[1][j]&1)<<63,8) for j in (0,8)),[])
        elif w==0x4ee0a821:  # CMLT.2D V1,V1,#0
            self.q[1]=sum(([255 if self.q[1][j]&128 else 0]*8 for j in (7,15)),[])
        elif w==0x4e201c20:  # AND.16B V0,V1,V0, including symbolic result bytes
            require(all(b in (0,255) for b in self.q[1]), "nonmask ABI result predicate")
            self.q[0]=[x if m else 0 for x,m in zip(self.q[0],self.q[1],strict=True)]
        else:
            return False
        return True

    def callee(self):
        p=self.x[8]
        require(p.area=="stack" and self.read(self.x[0],16)==self.read(Ptr("desc"),16),"wrong stack call layout")
        require((self.x[1],self.x[2],self.x[3])==("afterTag","end",self.layout!=0),"wrong read_field arguments")
        self.store(p,option("fieldStart","fieldEnd") if self.ok else [0]+[("unconstrained",i) for i in range(1,24)])
        self.count+=1
        self.x={i:v for i,v in self.x.items() if 19<=i<=29 or i==31}
        self.x[30]="continuation"
        self.cmp=None
        self.q={}

    def verify(self):
        valid_span=self.first<0 and self.bound<=0
        admitted=valid_span and self.tag<2
        empty=admitted and self.map and self.tag==0
        called=admitted and not empty
        success=empty or (called and self.ok)
        fields=[self.tag,"afterTag","afterTag"] if empty else [self.tag,"fieldStart","fieldEnd"]
        expected=option(*fields) if success else [0]*32
        require(self.reads==int(valid_span) and self.count==int(called),"wrong sequential read/call")
        require(self.read(Ptr("out"),32)==expected,"incorrect optional tagged span or padding")
        return self.reads*4 + self.count*2 + expected[0]


def checked_case(r,target,args):
    s=Tagged(*args)
    s.exec(r,target)
    return s.verify()


def run(img,core,out,check_case=checked_case,target_name="get_span"):
    names=("read_option","read_result","get_tagged","read_field","get_span")
    fns=[f for f in core["fns"] if f["name"]["module"]=="payload" and f["name"]["name"] in names]
    types=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
                                            ("TaggedSpan","Span","Layout","Option") for k in ("Struct","Enum"))]
    require(binding_digest(core, [fns, types]) == "f7ae0b404254872b9f76e0c87ddcd872a6a91193a698f9f4f16b3b60edff84f1",
            "Core tagged readers or data types changed")
    ids={f["name"]["name"]:i for i,f in enumerate(core["fns"]) if f["name"]["module"]=="payload"}
    entries=img.core_entries(core)
    target=entries[ids[target_name]][0]
    res={}
    theorems=[]
    for name in ("get_tagged","read_option","read_result"):
        r=Routine(*entries[ids[name]])
        optional=(0,1) if name=="get_tagged" else (int(name=="read_option"),)
        records=[]
        for layout,opt,first,bound,tag,ok in product(range(3),optional,(-1,0,1),(-1,0,1),range(3),(0,1)):
            records.append(check_case(r,target,(name,layout,opt,first,bound,tag,ok)))
        # Every byte in the >1 class follows identical unknown-data handling.
        # Keep the no-call/no-effect check over all 253 further concrete octets
        # after initial range checks admit the byte access.
        for tag,opt,layout,bound,ok in product(range(3,256),optional,range(3),(-1,0),(0,1)):
            check_case(r,target,(name,layout,opt,-1,bound,tag,ok))
        require(len(r.seen)==len(r.words),"uninterpreted tagged instructions")
        res["payload::"+name]=len(r.seen)
        expr="o.val==1" if len(optional)==2 else str(bool(optional[0])).lower()
        theorems.append(f"""def {name}Records : Array Nat := #{records}
theorem {name}_states : ∀ (l : Fin 3) (o : Fin {len(optional)}) (a b tag : Fin 3) (ok : Fin 2),
    {name}Records[(((((l.val*{len(optional)}+o.val)*3+a.val)*3+b.val)*3+tag.val)*2+ok.val)]! =
      result ({expr}) (a.val==0 && b.val<2) tag.val (ok.val==1) := by decide +kernel
""")
    out=Path(out).resolve()
    out.mkdir(exist_ok=True,parents=True)
    source=out/"TaggedRead.lean"
    source.write_text("""import Lean
set_option maxHeartbeats 4000000
def result (optional valid : Bool) (tag : Nat) (ok : Bool) : Nat :=
  let allowed := valid && tag<2
  let empty := allowed && optional && tag==0
  let called := allowed && !empty
  4*valid.toNat + 2*called.toNat + (empty || (called && ok)).toNat
theorem cursor (p stop len : Nat) (h : p<stop ∧ stop≤len ∧ len<2^64) :
    p+1 ≤ stop ∧ p+1 < 2^64 := by omega
"""+ "\n".join(theorems))
    formal=HERE.parent/"lean"
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(formal/".lake/build/lib/lean")]))
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(out),"-o",str(source.with_suffix(".olean")),
                    str(source)],cwd=formal,env=env,check=True)
    subprocess.run(["lake","env","leanchecker","TaggedRead"],cwd=formal,env=env,check=True)
    return res
