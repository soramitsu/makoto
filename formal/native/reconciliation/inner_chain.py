"""Connect ordered guards and selectors to the operand, execution and return models."""
from collections import defaultdict
from pathlib import Path
import json

import inner_effects as effects
import inner_join as join
import inner_paths as paths
import inner_returns as returns
import operand_proofs as proof
from open_operands import dims,check

REPORT = "ebc87598d7302141ea23cf900470120042557ca878a75b100c44559e9dd967db"
PINS = dict(join=join.REPORT,effects=effects.REPORT,paths=paths.REPORT,returns=returns.REPORT)


def slot(row):
    j,k,i,target,p,a,op,op2,vl,size,width,flag = row
    return f'⟨{j},"{k}",{i},"{target}",{p},{a},.{op},.{op2},{vl},{size},{width},{flag}⟩'


def assemble(headers,calls,events,tails):
    by = defaultdict(list)
    for entry in calls:
        by[entry[1]].append(entry)
    check([k for k,*_ in headers]==list(events)==list(tails),"other order")
    groups = []
    for i,(k,target,offset,count,gated,program) in enumerate(headers):
        gate,n,early,checks,erased = events[k]
        check(gate==gated and count==n==len(tails[k]),"different gate or count")
        if k not in by:
            continue
        choices = by[k]
        check((count,program) in ((1,None),(5,0)) and not gate and
              len(choices)==count and not (checks or erased),"unknown family")
        (_,_,e,(action,kind,arg,span)), = early
        check((e,action,kind,arg)==("e5","error","Undefined",""),"different early effect")
        ops = []
        for j,((fn,normal,pending),row) in enumerate(zip(tails[k],choices,strict=True)):
            check(fn==target and pending==[] and row[:4]==[offset+j,k,j,fn] and
                  row[8]==(0 if count==1 else 128<<j),"unmatched return or VL")
            ops.append("["+",".join("."+key for key in normal)+"]")
        members = ",".join(map(slot,choices))
        multi,bound = ("true","by decide") if count>1 else ("false","by decide")
        groups.append(f'⟨⟨{i},by decide⟩,"{k}","{target}","{span}",⟨{offset},by decide⟩,'
                      f'{multi},{bound},[{members}],[{",".join(ops)}]⟩')
    check(len(groups)==64 and sum(len(x) for x in by.values())==176 and len(by)==64,
          "missing count operations")
    return """import InnerChain
namespace NiuePay.InnerChain
open InnerEffects
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
noncomputable section
def groups : List Family64 := [
  """+",\n  ".join(groups)+"""]

theorem count : groups.length = 64 := by rfl
theorem all_sites : groups.flatMap Family64.choices = sites := by rfl

theorem decoders :
    groups.map (fun g => decoder g.index) = groups.map dec := by rfl

theorem programs :
    groups.map (fun g => bodyAt g.index) = groups.map body := by rfl

theorem selection :
    groups.all (fun g => lengths.all (validAt g)) = true := by decide +kernel

theorem every (g : Family64) (member : g ∈ groups) : Linked g := by
  refine ⟨List.map_inj_left.mp decoders g member,List.map_inj_left.mp programs g member,
    List.all_eq_true.mp selection _ member,?_⟩
  intro site chosen
  rw [← all_sites]
  exact List.mem_flatMap.mpr ⟨g,member,chosen⟩

#print axioms count
#print axioms all_sites
#print axioms decoders
#print axioms programs
#print axioms selection
#print axioms every
end
end NiuePay.InnerChain
"""



def project(args):
    files,indices = {},[]
    for k,filename in zip(PINS,["headers","calls","events","paths"],strict=True):
        check(PINS[k],"unpinned input")
        _,data = dims.pinned(getattr(args,k),PINS[k])
        for name,raw in data.items():
            if name.endswith(".lean"):
                check(files.setdefault(name[:-5],raw.decode())==raw.decode(),"different parent modules")
        indices.append(json.loads(data[filename+".json"]))
    files["InnerChain"] = (proof.HERE/"InnerChain.lean").read_text()
    files["ChainRows"] = assemble(*indices)
    for field,edit in [
            (0,lambda v:v[0].__setitem__(4,not v[0][4])),
            (1,lambda v:v[0].__setitem__(0,v[0][0]+1)),
            (1,lambda v:v[0].__setitem__(8,2048)),
            (2,lambda v:v[indices[1][0][1]][2][0].__setitem__(2,"e4")),
            (3,lambda v:v[indices[1][0][1]][0].__setitem__(2,None))]:
        changed = list(indices)
        changed[field] = json.loads(json.dumps(indices[field]))
        edit(changed[field])
        try:
            assemble(*changed)
        except ValueError:
            continue
        raise ValueError("accepted edited composition")
    report = dict(parents=PINS,decoders=3909,targets=64,calls=176,
                  mutations=["gate","ordinal","length","feature","pending"])
    return files,report


NEGATIVE = ["which true 512 = 3","which false 256 = 1",
            "lengthOf ⟨false,true,128,1024⟩ = 128","lengthOf ⟨true,true,128,1024⟩ = 1024"]
IMPORTS = "import ChainRows\nopen NiuePay.InnerChain"


def main():
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    for k in PINS:
        p.add_argument("--"+k,type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    args = p.parse_args()
    files,report = project(args)
    proof.seal(args,REPORT,files,{},report,IMPORTS,NEGATIVE)


if __name__=="__main__":
    main()

