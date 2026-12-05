"""Check the saved guard against all stores and writable loans of the closed literal, payload and UTF-8 fixtures."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_closed import abi_layout, closed_theorem, execute
from core_expr import Terms, boolean
from core_stack import StackPointer, stack_read
from flow import annotate, linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release.fixture_domains import FixtureDomains
from release.guards import compile_module, guard_site

MODULES = {"literal", "payload", "simdutf8"}


def store_shape(w):
    """Return a decoded (base, immediate byte displacement, byte width)."""
    vector = w >> 26 & 1
    op = w >> 22 & 3
    rn = w >> 5 & 31
    if w & 0x3a000000 == 0x28000000 and op % 2 == 0:
        require((w >> 23 & 3) == 2, "unsupported pair writeback")
        scale = w >> 30
        require(scale in ((0, 1, 2) if vector else (0, 2)), "unknown paired access width")
        width = 4 << (scale if vector else scale // 2)
        return rn, signed(w >> 15 & 127, 7)*width, 2*width
    if w & 0x3b000000 in (0x38000000,0x39000000) and (op == 0 or vector and op == 2):
        width = 16 if vector and op == 2 else 1 << (w >> 30)
        if w & 0x3b000000 == 0x39000000:
            return rn, (w >> 10 & 4095)*width, width
        require(w & 0x00200c00 == 0, "unsupported indexed or writeback store")
        return rn, signed(w >> 12 & 511, 9), width
    return None


def successors(pc, w):
    if w >> 26 == 5:
        return (pc + 4*signed(w % 2**26,26),)
    if w & 0xff000010 == 0x54000000 or w & 0x7e000000 == 0x34000000:
        return pc+4, pc+4*signed(w >> 5 & 0x7ffff,19)
    if w & 0x7e000000 == 0x36000000:
        return pc+4, pc+4*signed(w >> 5 & 0x3fff,14)
    return (pc+4,)


class Overlap(ValueError):
    pass


class GuardedUnits(FixtureDomains):
    def __init__(self, core, image, t, names, start, raw, guard, frame):
        super().__init__(core,image,t,names,start,raw)
        self.guard = guard
        self.frame = frame
        self.spill = frame + guard["fp_offset"] - guard["frameDepth"]
        self.stores = set()
        self.loans = defaultdict(set)
        self.reached = set()
        self.pcset = ()

    def protect(self, pc, start, width, kind):
        require(0 <= start <= start+width <= self.frame, "write outside live frame")
        if width and start < self.spill+8 and self.spill < start+width:
            raise Overlap(f"{kind} at {pc:#x} writes [{start},{start+width}) across guard [{self.spill},{self.spill+8})")

    def step(self, w, regs, get, put):
        # The evaluator forks by copying regs. Carry both raw successor PCs and
        # retain every matching word. Ambiguous PCs deliberately overapproximate.
        self.pcset = tuple(pc for pc in regs.get("guardPCs",(self.start,)) if
                           0 <= pc-self.start < len(self.code)*4 and self.code[(pc-self.start)//4] == w)
        require(self.pcset, "closed trace diverged from linked CFG")
        self.reached.update(self.pcset)
        regs["guardPCs"] = {q for pc in self.pcset for q in successors(pc,w)}
        for pc in self.pcset:
            if not self.guard["save"]+12 <= pc <= self.guard["branch"]:
                continue
            shape = store_shape(w)
            if shape is None:
                continue
            rn, offset, size = shape
            base = StackPointer(0) if rn==31 else regs.get(rn)
            require(isinstance(base,StackPointer) and len(regs[-3])==self.frame, "store without private base")
            at = base.offset+offset
            if pc == self.guard["save"]+12:
                require(at==self.spill and size==8, "save address disagrees with the canary decoder")
            else:
                self.protect(pc,at,size,"store")
                self.stores.add((pc,w,rn,base.offset,offset,at,size))
        return super().step(w,regs,get,put)

    def invoke(self, dest, regs, get):
        pc = dest - 4*signed(self.instruction % 2**26,26)
        require(pc in self.pcset and self.guard["save"]+12 < pc < self.guard["branch"],
                "unexpected fixture call")
        require(len(regs[-3])==self.frame, "invalid depth at fixture call")
        callee = dest
        cache = dest == self.cache_entry
        if cache:
            callee, = [a for a, (name,_) in self.entries.items() if name == "literal::format"]
        name, fn = self.entries[callee]
        loans = self.loans[(pc,dest)]
        def add(pointer, size, source):
            require(isinstance(pointer,StackPointer), "mutable loan lacks a private stack base")
            self.protect(pc,pointer.offset,size,source)
            loans.add((source,pointer.offset,size))
        reg = 0
        for param in fn["params"]:
            mode, index = param["mode"],param["local"]
            if mode=="Ghost":
                continue
            ty = fn["locals"][index]["ty"]
            if isinstance(ty,dict) and "Slice" in ty:
                if mode=="RefMut":
                    desc = regs[reg].offset
                    size = stack_read(self.t,regs,desc+8,64).literal
                    require(isinstance(size,int), "unbounded mutable slice")
                    add(stack_read(self.t,regs,desc,64),size,f"X{reg} mutable slice")
                else:
                    require(mode=="Ref", "unexpected slice ABI")
                reg += 1
            else:
                layout = abi_layout(self.core,ty)
                if mode=="RefMut" or mode=="Value" and layout.size>16:
                    add(regs[reg],layout.size,f"X{reg} writable object")
                reg += 1 if mode!="Value" or layout.size>16 else (layout.size+7)//8
        result = abi_layout(self.core,fn["ret"])
        if result.size>16:
            add(regs[8],result.size,"X8 indirect result")
        if cache:
            for r in (3,4):
                add(regs[r],2,f"X{r} literal cache")
        return super().invoke(dest,regs,get)


def trace(im,core,names,raw,site,frame):
    t = Terms()
    t.concrete_stack = True
    calls = GuardedUnits(core,im,t,names,site["start"],raw,site,frame)
    paths, excluded = execute(raw,{},t,boolean(True),1,True,site["start"],im,calls=calls)
    require(paths and not excluded, f"incomplete fixture execution: {excluded}")
    total,_ = t.outcomes(paths,1)
    require(site["failure"] not in calls.reached and site["branch"] in calls.reached, "unguarded return")
    return calls, closed_theorem(t, f"complete{site['start']}", total)


def changed_return(im,core,names,raw,site,frame,original_trace):
    pc,dest = next((pc,dest) for (pc,dest),ls in sorted(original_trace.loans.items())
                   if any(kind=="X8 indirect result" for kind,_,_ in ls))
    ws = words(raw)
    index = (pc-site["start"])//4
    setup = next(i for i in range(index-1,-1,-1) if ws[i]&0xffc003ff==0xd10003a8)
    original=ws[setup]
    modified=(original & ~(4095<<10)) | (-site["fp_offset"]<<10)
    data = bytearray(raw)
    struct.pack_into("<I",data,4*setup,modified)
    try:
        trace(im,core,names,bytes(data),site,frame)
    except Overlap as err:
        require("X8 indirect result" in str(err),"expected the redirected result to overlap")
        return {"pc":site["start"]+4*setup,"call":pc,"target":dest,"original":original,
                "mutated":modified,"fp_below_entry_sp":site["frameDepth"],
                "guard_below_entry_sp":site["frameDepth"]-site["fp_offset"],
                "result_bytes":next(width for kind,_,width in original_trace.loans[pc,dest] if kind.startswith("X8")),
                "reason":str(err)}
    raise ValueError("mutated hidden result survived")


def run(im,core,out):
    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    entries=im.core_entries(core)
    names={"::".join(fn["name"][k] for k in ("module","name")) for fn in core["fns"]}
    imports,probes=linkage(im)
    terminal,=[a for a,s in imports.items() if s=="___stack_chk_fail"]
    got,=[a for a,s in im.bind_names.items() if s==("___stack_chk_guard",1,0)]
    src=["import Lean","import Std.Tactic","set_option maxRecDepth 65536","set_option maxHeartbeats 2000000",
         "set_option linter.unusedVariables false",(HERE/"guard_indirect.lean.inc").read_text(),
         (HERE/"guard_indirect_unit.lean.inc").read_text(),"open Norito.Release.GuardWrites Norito.Release.UnitGuards"]
    routines=[]
    control=None
    for fid,(start,raw) in entries.items():
        fn=core["fns"][fid]
        if fn["name"]["module"] not in MODULES or not fn["test"]:
            continue
        ws=words(raw)
        depths,_=annotate(start,ws,set(im.starts),imports,probes)
        guard=guard_site(im,start,ws,depths,terminal,got)
        if not guard:
            continue
        require(fn["ret"]=="Unit" and not any(fn[k] for k in ("params","requires","effects")),
                "guarded Unit fixture must have a closed domain")
        name="::".join(fn["name"][k] for k in ("module","name"))
        frame=max(depths)
        traced,whole=trace(im,core,names,raw,guard,frame)
        src.append(whole)
        guard_below=frame-traced.spill
        effects=set()
        stores=[]
        for pc,w,rn,base,off,at,size in sorted(traced.stores):
            effects.add((frame-at,size))
            stores.append({"pc":pc,"word":w,"base_reg":rn,"base_above_sp":base,
                           "displacement":off,"above_sp":at,"width":size})
            src.append(f"example : decodeStore {w} = some ({rn},{off},{size}) := by decide +kernel")
        sites=[]
        for (pc,dest),loans in sorted(traced.loans.items()):
            w=ws[(pc-start)//4]
            target=(dest-pc)//4 % 2**26
            src.append(f"example : ({w} : Nat) = 37*2^26 + {target} := by decide +kernel")
            effects.add((frame,0))
            for _,at,size in loans: effects.add((frame-at,size))
            sites.append({"pc":pc,"target":dest,
                          "callee":traced.entries[dest][0] if dest!=traced.cache_entry else traced.cache_symbol,
                          "writable":[{"kind":k,"above_sp":at,"width":n} for k,at,n in sorted(loans)]})
        unvisited=[start+4*i for i,w in enumerate(ws) if guard["save"]+12 < start+4*i <= guard["branch"]
                   and start+4*i not in traced.reached and (store_shape(w) is not None or w>>26==37)]
        ranges=','.join(f'⟨{offset},{size}⟩' for offset,size in sorted(effects))
        src.extend([f'def allowed{fid} : List Range := [{ranges}]',
                    f'theorem separated{fid} : (allowed{fid}).all (fun r => fits {frame} r && misses {guard_below} r) = true := by decide +kernel',
                    f'theorem preserves{fid} (sp : Nat) (valid : {frame} ≤ sp) (before after : Mem)',
                    f'    (trace : Walk sp {frame} allowed{fid} before after) :',
                    f'    ∀ i, i < 8 → after (sp-{guard_below}+i) = before (sp-{guard_below}+i) :=',
                    f'  walk_intact valid (by decide +kernel) separated{fid} trace'])
        routines.append({"name":name,"start":start,"depth":frame,"guard_below_entry_sp":guard_below,
                         "reachable_stores":stores,"reachable_calls":sites,"unreached_store_or_call_pcs":unvisited})
        if name=="literal::literal_spelling_and_invalid_text":
            control=changed_return(im,core,names,raw,guard,frame,traced)
    require(len(routines)==8 and control, "missing guarded fixture")
    for label,word,expected in (("original",control["original"],"true"),("mutated",control["mutated"],"false")):
        src.append(f'theorem {label}IndirectSlot : (indirectX8 {word} {control["fp_below_entry_sp"]} {control["result_bytes"]}).map (misses {control["guard_below_entry_sp"]}) = some {expected} := by decide +kernel')
    path=out/"UnitGuardWrites.lean"
    path.write_text("\n".join(src)+"\n")
    compile_module(path,out)
    result={"image_sha256":sha(im.data),"entries":routines,"mutation":control,
            "lean_sha256":sha(path.read_bytes()),"assumptions":["valid private Darwin frame and stable process guard",
            "certified callees confine caller-visible writes to their mutable loans, private cache records and hidden return storage",
            "the closed Core-to-AArch64 symbolic evaluator and ABI layout model"]}
    write_json(out/"unit-guards.json",result)
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ("image","core","out"):
        parser.add_argument(k,type=Path)
    args=parser.parse_args()
    report=run(Image(args.image),json.loads(args.core.read_bytes()),args.out)
    print(f"Checked {len(report['entries'])} closed guard fixtures")
