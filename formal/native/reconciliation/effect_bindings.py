"""Check occurrence and structural distinguishability of the execution formals."""
from itertools import combinations
import json

import effect_graph as graph
import effect_values as values
import operand_proofs as proof
from open_operands import abi,check,dims


REPORT = "80546332387e07178ecfaacba75966fdfb3f39fbd8201437a643234c7bf14c04"
IMPORTS = "import EffectBindings\nopen NiuePay.EffectBindings"
FALSE = [
    "present (2,[1,1]) = true",
    "present (3,[0,2]) = true",
    "present (1,[]) = true",
    "([0,1,1,0] : List Nat).map (switch 0 1) = [0,1,1,0]",
]


def lean(pairs):
    lines = ["""import Std
namespace NiuePay.EffectBindings
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
def present (r : Nat × List Nat) := (List.range r.1).all (r.2.contains ·)
def switch (i j k : Nat) := if k = i then j else if k = j then i else k
"""]
    groups = []
    for i in range(0,len(pairs),48):
        name = f"batch{i}"
        groups.append(name)
        lines.append(f"def {name} : List (Nat × List Nat) := ["+
                     ",\n  ".join(f"({n},{list(xs)})" for n,xs in pairs[i:i+48])+"]")
        lines.append(f"theorem {name}_ok : {name}.all present = true := by decide +kernel")
    lines.append("def batches := ["+",".join(groups)+"]")
    lines.append("theorem checked : batches.all (·.all present) = true := by")
    lines.append("  simp only [batches,List.all_cons,List.all_nil,Bool.and_true,\n    "+
                 ",".join(g+"_ok" for g in groups)+"]")
    lines.append("""theorem observed {n : Nat} {uses : List Nat} (h : (n,uses) ∈ batches.flatten)
    (i : Nat) (bound : i < n) : i ∈ uses := by
  obtain ⟨b,mem,hit⟩ := List.mem_flatten.mp h
  have all : (List.range n).all (uses.contains ·) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp checked _ mem) _ hit
  simpa using List.all_eq_true.mp all i (List.mem_range.mpr bound)

theorem unchanged {n : Nat} {uses : List Nat} (h : (n,uses) ∈ batches.flatten)
    (rename : Nat → Nat) (same : uses.map rename = uses)
    (i : Nat) (bound : i < n) : rename i = i := by
  have m : uses.map rename = uses.map id := by simpa using same
  exact List.map_inj_left.mp m i (observed h i bound)

theorem swapped {n : Nat} {uses : List Nat} (h : (n,uses) ∈ batches.flatten)
    (i j : Nat) (bound : i < n) (different : i ≠ j) :
    uses.map (switch i j) ≠ uses := by
  intro same
  have eq := unchanged h _ same i bound
  simp [switch,Ne.symm different] at eq

#print axioms checked
#print axioms observed
#print axioms unchanged
#print axioms swapped
end NiuePay.EffectBindings
""")
    return "\n".join(lines)


def collect(sigs,target):
    patterns = {}
    names = {}
    swaps = total = 0
    for k,code in sorted(target.items()):
        params = sigs[k]["parameters"]
        xs = tuple(x[1] for x in graph.walk(values_freeze(code)) if x[0]=="arg")
        total += len(xs)
        check(set(xs)==set(range(len(params))),"missing or extra formal "+k)
        for i,j in combinations(range(len(params)),2):
            if params[i][3]!=params[j][3]:
                continue
            changed = tuple(j if x==i else i if x==j else x for x in xs)
            check(changed!=xs,"undetected transposition")
            swaps += 1
        names[k] = patterns.setdefault((len(params),xs),len(patterns))
    check((len(names),total,swaps)==(2509,46669,33300),"formal inventory")
    return list(patterns),names,total,swaps


def values_freeze(x):
    return tuple(map(values_freeze,x)) if isinstance(x,list) else x


def main():
    a = graph.iv.options(__doc__,["arm","values"])
    _,data = dims.pinned(a.values,values.REPORT)
    _,sig = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    patterns,names,total,swaps = collect(json.loads(sig["signatures.json"]),json.loads(data["targets.json"]))
    report = dict(values=values.REPORT,signatures=abi.REPORT,targets=len(names),uses=total,
                  swaps=swaps,patterns=len(patterns))
    print(report,flush=True)
    proof.seal(a,REPORT,dict(EffectBindings=lean(patterns)),
               dict(patterns=patterns,targets=names),report,IMPORTS,FALSE)


if __name__=="__main__":
    main()
