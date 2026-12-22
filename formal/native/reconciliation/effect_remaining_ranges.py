"""Proofs on actual programs for the ordinary rows of the deferred family."""
from open_operands import check


HEADER = """import RemainingRanges
namespace NiuePay.RemainingRanges
open RemainingEffect OperandCorpus OperandMachine OperandSites
open ExecutionOperands ExecutionOperands.Fixed
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option autoImplicit false
noncomputable section
"""


def proof(k,mode,idx,slots):
    check(all(x.startswith("b") for x in slots),"nonordinary operand")
    arg = ["a"+x[1:] for x in slots]
    fields = ",".join(".base "+x+" (by rfl)" for x in arg)
    values = ",".join("source r.word.toNat () "+x for x in arg)
    minimum = 0
    tail = "trivial"
    length = {"a0":128,"a5":256,"a6":512,"a7":1024,"a8":2048}[arg[0]]
    sizes = {"a32":8,"a58":16,"a14":32,"a16":64}
    size = "width r" if arg[2]=="a2" else f"(by decide : {sizes[arg[2]]} ∈ InnerEffects.sizes)"
    if mode=="extend":
        minimum,w = {"a58":(2,16),"a14":(3,32)}[arg[5]]
        tail = f"extension r {minimum} {w} (by decide) guard"
    if mode=="moveP":
        tail = {
            "a69":"(by decide : 0 < (8 : Nat))",
            "a130":"Nat.lt_trans ((Pieces.read r.word.toNat (.join (.field field4) (.field field34))).isLt) (by decide : 8 < 64)",
            "a131":"Nat.lt_trans ((slice field58 r.word.toNat).isLt) (by decide : 2 < 16)",
            "a132":"Nat.lt_trans ((slice field34 r.word.toNat).isLt) (by decide : 4 < 32)"
        }[arg[3]]
    if mode in ("recip","rsqrt"):
        tail = "rfl"
    return f"""
def record{k} : Ticket :=
  ⟨⟨{idx},by decide⟩,.{mode},{minimum},([], [{fields}]),by rfl⟩

theorem safe{k} : Safe record{k} := by
  intro r guard args h same
  have out : invoke (context OperandEntry.sail false r) record{k}.program h false =
      some [{values}] := by rfl
  have eq := Option.some.inj (same.symm.trans out)
  subst args
  exact ⟨(by decide : {length} ∈ InnerEffects.lengths),{size},{tail}⟩
"""


def render(rows,calls,programs):
    kinds = {r["target"]:r["source"] for r in rows}
    lines = [HEADER]
    names = []
    for n,_,_,target,idx,_,_,ordinary in calls:
        if ordinary:
            locals_,fields = programs[idx]
            check(not locals_,"unexpected history")
            lines.append(proof(n,kinds[target],idx,fields))
            names.append(n)
    entries = ",".join("record"+str(n) for n in names)
    lines.append(f"def inventory := [{entries}]")
    lines.append("""
theorem cons {t : Ticket} {ts : List Ticket} (hd : Safe t) (tail : ∀ u ∈ ts, Safe u) :
    ∀ u ∈ t :: ts, Safe u := by
  intro u h
  rcases List.mem_cons.mp h with eq | mem
  · exact eq.symm ▸ hd
  · exact tail u mem

theorem each : ∀ t ∈ inventory, Safe t := by
  unfold inventory""")
    lines.extend("  apply cons safe"+str(n) for n in names)
    lines.append("""  simp

def ordinary : Binding → Bool
  | b => match b.target.source with | .rotate | .duplicateQ => false | _ => true

def code (b : Binding) := (b.program,b.target.source)
def key (t : Ticket) := (t.number.val,t.mode)

theorem tied : inventory.map key = ((bindings.filterMap id).filter ordinary).map code := by rfl

theorem supply (b : Binding) (here : b ∈ bindings.filterMap id) (ordinaryRow : ordinary b = true) :
    ∃ t ∈ inventory, t.number.val = b.program ∧ t.mode = b.target.source ∧ Safe t := by
  have mem : code b ∈ inventory.map key := by
    rw [tied]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨here,ordinaryRow⟩)
  obtain ⟨t,h,eq⟩ := List.mem_map.mp mem
  exact ⟨t,h,congrArg Prod.fst eq,congrArg Prod.snd eq,each t h⟩

#print axioms cons
#print axioms each
#print axioms tied
#print axioms supply
end
end NiuePay.RemainingRanges
""")
    return "\n".join(lines)
