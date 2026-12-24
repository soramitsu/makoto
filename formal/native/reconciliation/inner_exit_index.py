"""Bind each checked C return suffix to the corresponding ordered decoder label."""
from collections import Counter
import json
from pathlib import Path

import inner_join
import inner_returns
from open_operands import check, dims


def generate(returns: Path, join: Path) -> dict[str,str]:
    report,rr = dims.pinned(returns,inner_returns.REPORT)
    _,jr = dims.pinned(join,inner_join.REPORT)
    labels = json.loads(jr["labels.json"])
    paths = json.loads(rr["paths.json"])
    graph = json.loads(rr["graph.json"])
    names = {key:n for n,key in enumerate(sorted(graph))}
    check(len(names)==report["support"]==872 and len(paths)==3909,"return graph")
    check(len(labels)==report["calls"]==11235 and
          Counter(k for k,_,_ in labels)=={k:len(v) for k,v in paths.items()},"return coverage")
    seen,steps,table = Counter(),[],{}
    ordered = []
    for k,i,target in labels:
        call,normal,pending = step = paths[k][i]
        check(i==seen[k] and call==target,"decoder or execution name mismatch")
        seen[k] += 1
        steps.append(step)
        mode = names[call] if pending is None else tuple(pending)
        ordered.append("e"+str(table.setdefault((tuple(normal),mode),len(table))))
    original,count = inner_returns.module(graph,steps)
    check(original.encode()==rr["ReturnRows.lean"] and count==len(table)==261,"summary order")
    check(sum(pending is None for _,_,pending in steps)==report["unchecked"]==398,
          "unchecked execution transfers")
    lines = ["import ReturnRows","import InnerJoinRows","namespace NiuePay.InnerExitIndex",
             "open InnerReturns","set_option autoImplicit false","set_option maxRecDepth 65536",
             "set_option maxHeartbeats 64000000","noncomputable section"]

    def group(key,ty,items):
        blocks = []
        for i in range(0,len(items),64):
            blocks.append(key+str(i))
            lines.append(f"def {key}{i} : List {ty} := ["+",".join(items[i:i+64])+"]")
        lines.append(f"def {key} : List {ty} := ["+",".join(blocks)+"].flatten")

    group("names","String",[json.dumps(k) for k in names])
    lines.append("""abbrev Ticket := {x : Exit // x ∈ summaries}

def row (i : Nat) (x : Exit) (h : summaries[i]? = some x) : Ticket :=
  ⟨x,List.mem_of_getElem? h⟩""")

    def operations(seq):
        return "["+",".join("."+z for z in seq)+"]"

    for (normal,mode),i in table.items():
        branch = f".inr {mode}" if isinstance(mode,int) else ".inl "+operations(mode)
        lines.append(f"def e{i} : Ticket := row {i} ⟨{operations(normal)},{branch}⟩ rfl")
    group("tickets","Ticket",ordered)
    lines.append("""def exits := tickets.map Subtype.val

def unchecked (x : Exit) : Bool := x.mode.isRight

def destination (x : Exit) : Option String :=
  match x.mode with
  | .inr i => names[i]?
  | .inl _ => none

def expected (x : Exit) (l : InnerJoin.Label) : Option String :=
  if unchecked x then some l.target else none

theorem closure : names.length = 872 ∧ closed.length = 872 := by exact ⟨rfl,rfl⟩
theorem summaryCount : summaries.length = 261 := by rfl
theorem count : exits.length = 11235 := by rfl
theorem checkedCount : exits.countP (fun x => !unchecked x) = 10837 := by decide +kernel
theorem uncheckedCount : exits.countP unchecked = 398 := by decide +kernel
theorem targets : exits.map destination =
    List.zipWith expected exits (InnerJoin.labels InnerJoin.inventory) := by rfl

theorem lookup (n : Nat) (l : InnerJoin.Label)
    (h : (InnerJoin.labels InnerJoin.inventory)[n]? = some l) :
    ∃ x : InnerReturns.Exit, exits[n]? = some x ∧ x ∈ InnerReturns.summaries ∧
      ∀ i, x.mode = .inr i → names[i]? = some l.target := by
  have bound := (List.getElem?_eq_some_iff.mp h).choose
  have lt : n < exits.length := by rw [count,← InnerJoin.volume]; exact bound
  have tk : n < tickets.length := by simpa only [exits,List.length_map] using lt
  let x := tickets[n]
  have here : exits[n]? = some x.val := by
    rw [exits,List.getElem?_map,List.getElem?_eq_getElem tk]
    rfl
  refine ⟨x.val,here,x.property,?_⟩
  have same := congrArg (fun xs : List (Option String) => xs[n]?) targets
  simp only [List.getElem?_map,List.getElem?_zipWith,here,h,Option.map_some] at same
  have eq : destination x.val = expected x.val l := Option.some.inj same
  intro i mode
  simpa only [destination,expected,unchecked,mode,Sum.isRight,if_true] using eq

#print axioms closure
#print axioms summaryCount
#print axioms count
#print axioms checkedCount
#print axioms uncheckedCount
#print axioms targets
#print axioms lookup
end
end NiuePay.InnerExitIndex""")
    return {"ExitIndex":"\n".join(lines)+"\n"}
