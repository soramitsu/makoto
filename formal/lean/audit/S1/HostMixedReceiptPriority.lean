import HostMixedReceiptReordered

/-! Choose whole premises near the claim, preserving the original
    order in the resulting context. No ranking property is needed
    for validity. The caller can only omit facts from the source. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Focus
open NativeProof EvidenceReplay

abbrev Names := List Raw.Full.Goal.Name

structure Fact where
  index : Nat
  vars : Names
  exactHit : Bool
  defines : Option Raw.Full.Goal.Name

def fact (claim : Term) (x : Term × Nat) : Fact :=
  let head := match x.1 with
    | .bin .eq (.var v) _ => some v
    | _ => none
  ⟨x.2,x.1.free.eraseDups,decide (x.1 = .prop false ∨ x.1 = claim),head⟩

structure Score where
  row : Fact
  near : Nat
  binding : Bool

def score (known : Names) (r : Fact) : Option Score := do
  let n := (r.vars.filter known.contains).length
  guard (r.exactHit || n > 0)
  return ⟨r,n,r.defines.any known.contains⟩

def before (x y : Score) : Bool :=
  if x.row.exactHit != y.row.exactHit then x.row.exactHit
  else if x.binding != y.binding then x.binding
  else if x.near != y.near then x.near > y.near
  else if x.row.vars.length != y.row.vars.length then x.row.vars.length < y.row.vars.length
  else x.row.index >= y.row.index

def groups (rows : List Fact) : Nat → Names → List Nat → List Nat
  | 0,_,kept => kept
  | n+1,known,kept =>
    let cand := (rows.filter fun f => !kept.contains f.index).filterMap (score known)
    let chosen := ((cand.mergeSort before).take 8).map Score.row
    if chosen.isEmpty then kept
    else groups rows n (known ++ chosen.flatMap Fact.vars).eraseDups (kept ++ chosen.map Fact.index)

def focus (g : Obligation) : Obligation :=
  if g.hyps.length ≤ 128 then g else
    let chosen := groups (g.hyps.zipIdx.map (fact g.claim)) 5 g.claim.free.eraseDups []
    {g with hyps := Raw.Full.Goal.Cert.kept chosen.contains g.hyps}

theorem restore [Meaning] {p : Schema.Program} {g : Obligation}
    (h : (focus g).Valid p) : g.Valid p := by
  unfold focus at h
  split at h
  · exact h
  intro ρ bound hyps
  apply h ρ bound
  intro t mem
  obtain ⟨x,kept,rfl⟩ := List.mem_map.mp mem
  have found := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp kept).1
  exact hyps _ (List.mem_iff_getElem?.mpr ⟨_,found⟩)

end Receipts.Focus

#print axioms Receipts.Focus.restore
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
