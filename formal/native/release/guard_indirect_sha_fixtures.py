"""Verify the complete caller and callee writes in each closed release SHA/schema test."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import annotate, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.guards import compile_module, guard_site
from sha_bytes import Ptr, plus, scalar
from sha_test_entries import Test


class Overlap(ValueError):
    pass


def writes_memory(w):
    return (w >> 22 & 1) == 0 and (w & 0x3a000000 == 0x28000000 or
                                    w & 0x3b000000 in (0x39000000,0x38000000))


class Protected(Test):
    def __init__(self,img,imports,targets,site,depth):
        super().__init__(img,imports,targets)
        self.site = site
        self.depth = depth
        self.slot = site["fp_offset"]-site["frameDepth"]
        self.saved = False
        self.checked = False
        self.active = None
        self.observed = defaultdict(set)
        self.sites = defaultdict(set)
        self.writes_this_step = []
        self.calling = False
        self.dynamic_stores = 0

    def check_range(self, p, n, kind):
        require(isinstance(p,Ptr) and p.region=="stack" and self.sp <= p.offset <= p.offset+n <= 0,
                f"{kind}: invalid private range")
        if n and p.offset < self.slot+8 and self.slot < p.offset+n:
            raise Overlap(f"{kind} at {self.current:#x} crosses guard [{self.slot},{self.slot+8}) "
                          f"with write [{p.offset},{p.offset+n})")

    def cut(self,addr,code,pc):
        if self.active is not None:
            site,base,index = self.active
            require(self.writes_this_step,"memory store has no observed write")
            self.observed[site].add((base,index,tuple(self.writes_this_step)))
            self.dynamic_stores += 1
        self.writes_this_step = []
        self.active = None
        self.current = addr+4*pc
        w = code[pc]
        if self.saved and not self.checked and writes_memory(w):
            rn = w >> 5 & 31
            base = Ptr("stack",self.sp) if rn==31 else self.reg[rn]
            require(isinstance(base,Ptr) and base.region=="stack","store base not private")
            index = scalar(self.reg[w >> 16 & 31]) if w & 0x3b200000 == 0x38200000 else 0
            self.active = (self.current,base.offset,index)
        return super().cut(addr,code,pc)

    def io(self,p,n,value=None):
        if value is not None and self.current==self.site["save"]+12:
            require(p==Ptr("stack",self.slot) and value==Ptr("guard-value") and n==8,
                    "incorrect saved process guard")
            self.saved=True
        elif value is not None and self.saved and not self.checked and not self.calling:
            require(self.active is not None, "unclassified caller write")
            self.check_range(p,n,"caller store")
            self.writes_this_step.append((p.offset,n))
        elif value is None and self.current==self.site["checkAt"]+12*self.site["reversed_loads"]:
            require(self.saved and p==Ptr("stack",self.slot) and n==8, "incorrect guard reload")
            self.checked=True
        return super().io(p,n,value)

    def call(self,target):
        require(self.saved and not self.checked and self.sp == -self.depth, "unexpected SHA call frame")
        mod,fn = self.targets[target].split("::")
        wide = mod=="sha512"
        writable=[]
        def loan(p,n,kind):
            self.check_range(p,n,kind)
            writable.append((kind,p.offset,n))
        if fn=="compress":
            loan(self.reg[0],64 if wide else 32,"X0 mutable compressor state")
        elif wide and fn in ("finalize","digest"):
            reg=1 if fn=="finalize" else 2
            desc=self.reg[reg]
            loan(self.io(desc,8),scalar(self.io(plus(desc,8),8)),f"X{reg} mutable output slice")
        elif not wide and fn in ("digest","finalize","digest224"):
            loan(self.reg[8],28 if fn=="digest224" else 32,"X8 indirect result")
        else:
            require(mod=="sha256" and fn=="schema_hash","unrecognized SHA fixture call")
        self.sites[self.current,target].add(tuple(writable))
        self.calling=True
        try:
            super().call(target)
        finally:
            self.calling=False


def mutate(img,imports,targets,site,depth,raw,test):
    (pc,target), = test.sites
    ws=words(raw)
    index=(pc-site["start"])//4
    i=next(i for i in range(index-1,-1,-1) if ws[i]&0xffc003ff==0x910003e8)
    old=ws[i]
    new=old+8*(1<<10)
    data=bytearray(raw)
    struct.pack_into("<I",data,i*4,new)
    try:
        Protected(img,imports,targets,site,depth).run(site["start"],bytes(data))
    except Overlap as e:
        require("X8 indirect result" in str(e),"wrong mutation rejection")
        return dict(pc=site["start"]+i*4,call=pc,target=target,original=old,mutated=new,
                    frame=depth,guard=test.slot,width=28,error=str(e))
    raise ValueError("shifted SHA-224 output survived the guard checks")


def run(img,core,out):
    out=Path(out).resolve()
    out.mkdir(exist_ok=True,parents=True)
    entries=img.core_entries(core)
    names={a:"::".join(core["fns"][i]["name"][k] for k in ("module","name")) for i,(a,_) in entries.items()}
    imports,probes=linkage(img)
    terminal,=[pc for pc,name in imports.items() if name=="___stack_chk_fail"]
    got,=[pc for pc,s in img.bind_names.items() if s==("___stack_chk_guard",1,0)]
    source=["import Lean","set_option maxRecDepth 65536","set_option maxHeartbeats 0",
            (HERE/"guard_indirect.lean.inc").read_text(),(HERE/"guard_indirect_unit.lean.inc").read_text(),
            (HERE/"guard_indirect_sha_fixtures.lean.inc").read_text(),
            "open Norito.Release.GuardWrites Norito.Release.UnitGuards Norito.Release.ShaFixtureGuards"]
    rows=[]
    mutation=None
    for fid,(start,raw) in entries.items():
        fn=core["fns"][fid]
        if not fn["test"] or fn["name"]["module"] not in ("sha2","sha512","sha256"):
            continue
        require(fn["ret"]=="Unit" and not any(fn[k] for k in ("params","effects","requires")), "open SHA fixture")
        ws=words(raw)
        depths,_=annotate(start,ws,set(img.starts),imports,probes)
        frame=max(depths)
        site=guard_site(img,start,ws,depths,terminal,got)
        if site is None:
            require(names[start] == "sha512::update_prefix_respects_extent_and_preserves_state_on_refusal"
                    and ws == [0x52800000, 0xd65f03c0], "unrecognized unguarded SHA fixture")
            continue
        test=Protected(img,imports,names,site,frame)
        test.run(start,raw)
        require(test.saved and test.checked and test.reg[0]==0 and (site["failure"]-start)//4 not in test.seen,
                "incomplete guarded execution")
        allowed=set()
        stores=[]
        for pc,traces in sorted(test.observed.items()):
            w=ws[(pc-start)//4]
            seq=sorted(traces)
            for i in range(0,len(seq),16):
                chunk=",".join(f"({base},{idx},[{','.join(f'({at},{n})' for at,n in obs)}])"
                               for base,idx,obs in seq[i:i+16])
                source.append(f"example : [{chunk}].all (resolved {w}) = true := by decide +kernel")
            effects=set(span for _,_,seen in traces for span in seen)
            allowed.update(effects)
            stores.append({"pc":pc,"word":w,"destination_register":w >> 5 & 31,
                           "distinct_effective_addresses":len(traces),
                           "ranges":[{"offset_from_entry_sp":a,"bytes":n} for a,n in sorted(effects)]})
        calls=[]
        for (pc,target),choices in sorted(test.sites.items()):
            w=ws[(pc-start)//4]
            source.append(f"example : callTarget {pc} {w} = some {target} := by decide +kernel")
            allowed.add((-frame,0))
            for writable in sorted(choices):
                allowed.update((a,n) for _,a,n in writable)
                calls.append({"pc":pc,"target":target,"callee":names[target],
                              "writable":[{"kind":k,"offset_from_entry_sp":a,"bytes":n} for k,a,n in writable]})
        inactive=[]
        for i,w in enumerate(ws):
            pc=start+4*i
            if site["save"]+12 < pc <= site["branch"] and (writes_memory(w) or w>>26==37):
                if i not in test.seen:
                    inactive.append(pc)
                elif writes_memory(w):
                    require(pc in test.observed,"unaccounted reachable store")
                else:
                    require(any(k[0]==pc for k in test.sites),"unaccounted reachable call")
        ranges=','.join(f"⟨{-a},{n}⟩" for a,n in sorted(allowed))
        guard=-test.slot
        source.extend([f"def windows{fid} : List Range := [{ranges}]",
                       f"theorem safe{fid} : windows{fid}.all (fun r => fits {frame} r && misses {guard} r) = true := by decide +kernel",
                       f"theorem preserves{fid} (sp : Nat) (valid : {frame} ≤ sp) (a b : Mem)",
                       f"    (writes : Walk sp {frame} windows{fid} a b) : ∀ j, j<8 → b (sp-{guard}+j) = a (sp-{guard}+j) :=",
                       f"  walk_intact valid (by decide +kernel) safe{fid} writes"])
        rows.append(dict(name=names[start],start=start,frame=frame,guard_offset_from_entry_sp=test.slot,
                         dynamic_store_instructions=test.dynamic_stores,caller_stores=stores,calls=calls,
                         unreached_body_stores_or_calls=inactive))
        if names[start]=="sha2::sha224_known_answer":
            mutation=mutate(img,imports,names,site,frame,raw,test)
    require(len(rows)==6 and mutation is not None,"missing SHA/schema proof")
    m=mutation
    source.extend([f"theorem originalResult : resultX8 {m['original']} {m['frame']} = some ({m['guard']-m['width']}) := by decide +kernel",
                   f"theorem overlappingResult : resultX8 {m['mutated']} {m['frame']} = some ({m['guard']+8-m['width']}) ∧",
                   f"    ({-m['frame']} : Int) ≤ {m['guard']+8-m['width']} ∧ ({m['guard']+8-m['width']} : Int) ≤ {m['guard']} ∧",
                   f"    ({m['guard']} : Int)+8 = {m['guard']+8-m['width']} + {m['width']} ∧ ({m['guard']} : Int)+8 ≤ 0 := by decide +kernel"])
    output=out/"ShaFixtureGuards.lean"
    output.write_text("\n".join(source)+"\n")
    compile_module(output,out)
    result=dict(image_sha256=sha(img.data),entries=rows,mutation=m,lean_sha256=sha(output.read_bytes()),
                assumptions=["valid private Darwin stack and stable process guard",
                             "total certified SHA/schema callees confine caller-visible writes to their declared mutable regions",
                             "AArch64 symbolic executor for the closed aggregate and fixed-array ABI"])
    write_json(out/"sha-fixture-guards.json",result)
    return result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("image","core","out"): p.add_argument(k,type=Path)
    a=p.parse_args()
    result=run(Image(a.image),json.loads(a.core.read_bytes()),a.out)
    print(f"Checked {len(result['entries'])} SHA/schema fixtures")
