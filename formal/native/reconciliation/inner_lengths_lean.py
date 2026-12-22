"""Emit compact selector trees and a tagged inventory in sealed site order."""
from execution_writes_lean import Proof
from inner_lengths_paths import check,shape


def rendering(tree):
    _,fallback,branches = tree
    fallback = {"unit":"unit","assert":"assertion"}[fallback]
    terms = []
    for k,child in branches:
        if isinstance(child,int):
            arm = f".direct {child}"
        else:
            _,fallback2,rows = child
            fallback2 = {"unit":"unit","assert":"assertion"}[fallback2]
            arm = ".nested ["+", ".join(f"({n},{i})" for n,i in rows)+"] ."+fallback2
        terms.append(f"({k},{arm})")
    return "⟨["+", ".join(terms)+"], ."+fallback+"⟩"


def program(records,traces):
    ids = {}
    proof = Proof()
    proof.lines = []
    defs,items = [],[]
    for name,r in sorted(records.items()):
        arity = len(r["c_calls"])
        trace = traces[name]
        left,right = shape(r["source"]),shape(r["emitted"])
        key = r["mode"],left,right,trace
        if key not in ids:
            i = ids[key] = len(ids)
            if trace is not None:
                proof.add(i,*trace)
                mode = f".size t{i} "+str(r["mode"]=="joined").lower()
            elif r["mode"]=="insert":
                mode = ".insert"
            else:
                mode = ".length "+str(r["mode"]=="SVL").lower()
            align = (f"by unfold Aligned; change Pruned sail{i} c{i}; unfold Pruned; decide" if r["mode"]=="insert"
                     else "by rfl")
            defs.extend([
                f"def sail{i} : Tree := {rendering(left)}",
                f"def c{i} : Tree := {rendering(right)}",
                f"def row{i} (i : Nat) : Row := ⟨{mode},sail{i},c{i},i,{arity}⟩",
                f"theorem aligned{i} (i : Nat) : Aligned (row{i} i) := {align}",
                f"theorem valid{i} (i : Nat) : Guarded (row{i} i) := by",
                f"  simp only [Guarded,row{i}]",
                "  decide",
                f"def proof{i} (i : Nat) (h : i+{arity} ≤ 11235) : Certified :=",
                f"  ⟨row{i} i,aligned{i} i,valid{i} i,by rfl,h⟩",
                f"#print axioms aligned{i}",f"#print axioms valid{i}",
                "",
            ])
        r["program"] = ids[key]
        r["inventory_index"] = len(items)
        items.append(f"proof{ids[key]} {r['offset']} (by decide)")
    check(len(items)==1769 and len(ids)==9,"changed selector shapes")
    pages = []
    for i in range(0,len(items),64):
        part = ",\n  ".join(items[i:i+64])
        pages.append(f"page{i}")
        defs.append(f"def page{i} : List Certified := [\n  {part}]")
    lines = ["import InnerLengths","namespace NiuePay.InnerLengths",
             "open ExecutionWrites","set_option autoImplicit false",
             "set_option maxRecDepth 32768","set_option maxHeartbeats 8000000","",
             *proof.lines,"",*defs,"",
             "def qualified : List Certified := ["+",".join(pages)+"].flatten",
             "def inventory : List Row := qualified.map Certified.row",
             "theorem count : inventory.length = 1769 := by rfl",
             "theorem calls : (inventory.map Row.count).sum = 9095 := by rfl",
             "theorem every (r : Row) (member : r ∈ inventory) : Correct r := by",
             "  obtain ⟨d,_,rfl⟩ := List.mem_map.mp member",
             "  exact terminal d",
             "#print axioms count","#print axioms calls","#print axioms every",
             "end NiuePay.InnerLengths",""]
    return "\n".join(lines)
