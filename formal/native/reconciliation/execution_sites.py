#!/usr/bin/env python3
"""Index the outer condition separately from the operand program."""
from collections import Counter
import json
from pathlib import Path

import execution_closure as corpus
import execution_condition as gates
import execution_entry as entry
import execution_scalar as scalar
import execution_writes as writes
from open_operands import abi,check,dims
import operand_proofs as proof

REPORT = "e209eb26f9432344d8b1d84de75146cfbd655f07910de52a778f5699a2699c85"
PARENTS = dict(closure=corpus.REPORT,condition=gates.REPORT,entry=entry.REPORT,
               scalar=scalar.REPORT,writes=writes.REPORT)
FALSE = ["Condition.model 4 1 = true","Condition.model 0 14 = false",
         "ExecutionHelpers.supports false 0 = true","(4817 : Nat) < 4817"]


def table(sites):
    """Keep repeated sites and check every natural index before conversion to Fin."""
    lines = ["import OperandSites","namespace NiuePay.OrderedSites",
             "open OperandSites OperandMachine","set_option autoImplicit false",
             "set_option maxHeartbeats 32000000","set_option maxRecDepth 65536",
             "noncomputable section"]
    pages = []
    for i in range(0,len(sites),96):
        name = "p"+str(i)
        pages.append(name)
        row = sites[i:i+96]
        data = ",".join(f"({str(g).lower()},{k})" for g,k in row)
        lines.append(f"def {name} : List (Bool × Nat) := [{data}]")
    lines.extend(["def rows := ["+",".join(pages)+"].flatten",
                  "theorem count : rows.length = 11235 := by rfl",
                  "theorem flags : rows.countP Prod.fst = 1078 := by decide +kernel",
                  "theorem bounded : rows.all (fun x => x.2 < 4817) = true := by decide +kernel",
                  "def site (x : {q // q ∈ rows}) : Site :=",
                  "  ⟨x.val.1,⟨x.val.2,of_decide_eq_true ((List.all_eq_true.mp bounded) _ x.property)⟩⟩",
                  "theorem every (x : {q // q ∈ rows}) (r : Registers) (ok : atCall (site x) r) :",
                  "    ∃ result, ∀ c, evaluate (site x) r ok c = some result := both _ _ ok",
                  "#print axioms count","#print axioms flags","#print axioms bounded",
                  "#print axioms every","end","end NiuePay.OrderedSites",""])
    return "\n".join(lines)


def extract(a):
    records = {}
    files = {}
    for key,pin in PARENTS.items():
        report,raw = dims.pinned(getattr(a,key),pin)
        check(report["model"] == abi.dec.MODEL,"model")
        if key == "entry":
            check(report["parents"].items() >= (PARENTS.items() - {("entry",pin)}),
                  "incompatible proof modules")
            files = {k[:-5]:v.decode() for k,v in raw.items() if k.endswith(".lean")}
        records[key] = {k[:-5]:json.loads(v) for k,v in raw.items() if k.endswith(".json")}
    _,source = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    expected = json.loads(source["sites.json"])
    order = records["closure"]["calls"]
    programs = records["closure"]["programs"]
    locals_ = records["closure"]["locations"]
    traces = records["writes"]["traces"]
    gated = records["condition"]["gates"]
    check({i for i,e in enumerate(records["scalar"]["forms"]) if "in_it" in json.dumps(e)}
          == {22},"unexpected IT dependency")
    check(expected.keys() == order.keys() and gated.keys() <= order.keys(),"wrong site coverage")
    sites,labels,conditions,states = [],[],Counter(),[]
    for k,ids in order.items():
        g = k in gated
        for i,(idx,actual) in enumerate(zip(ids,expected[k]["calls"],strict=True)):
            names,atoms = programs[idx]
            check(len(atoms) == (len(actual[0]) or 1) and 0 <= idx < 4817,"program length")
            ts = [locals_[int(n[1:])][-1] for n in names]+[int(n[1:]) for n in atoms if n[0]=="w"]
            check(all(traces[t][0] == g for t in ts),"gate inconsistent with write")
            if g:
                conditions["write" if ts else "outer_only"] += 1
            for j,key in enumerate(atoms):
                if key == "s22":
                    check(g,"unguarded IT")
                    states.append([k,i,j])
            sites.append((g,idx))
            labels.append([k,i,expected[k]["target"]])
    check(len(sites)==11235 and len(set(sites))==4821 and len(states)==24 and
          conditions==dict(write=404,outer_only=674),"missing outer control")
    files["OperandSites"] = (proof.HERE/"OperandSites.lean").read_text()
    files["OrderedSites"] = table(sites)
    info = dict(parents=PARENTS,model=abi.dec.MODEL,signatures=abi.REPORT,
                conditions=conditions,programs=len(set(sites)),calls=len(sites),it=len(states))
    return files,dict(labels=labels,sites=sites,it=states),info


def main():
    p = proof.parser(__doc__)
    for k in PARENTS:
        p.add_argument("--"+k,type=Path,required=True)
    args = p.parse_args()
    files,items,info = extract(args)
    proof.seal(args,REPORT,files,items,info,"import OrderedSites\nopen NiuePay",FALSE)
    print("Checked 11,235 ordered call sites, 1,078 outer conditions and 24 IT read positions.")


if __name__ == "__main__":
    main()
