import HostMixedReceiptDivision

/-! Lift validity of the generated quotient problem along the
    simultaneous valuation extension. Both the original target and
    the retained premises are preserved, with real quotient bounds. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.OrderedReads

def arithmetic (g : Obligation) (a : Term) (d : Int) : Obligation :=
  let v := Fields.nameAt (Indexed.next g) 0
  let q := Term.var v.name
  {g with
    binders := g.binders ++ [v]
    hyps := g.hyps.map (swapOut a d q) ++ [fact a d q]
    claim := swapOut a d q g.claim}

def lower (g : Obligation) : Option Obligation :=
  match g.hyps.findSome? divide with
  | some (a,d) =>
    if decide (0 < d) && Fields.safe (Indexed.next g) g && a.low (Indexed.next g) then
      some (arithmetic g a d)
    else none
  | none => none

variable [Meaning] {p : Schema.Program} {g h : Obligation} {a : Term} {d : Int}

theorem discharged (pos : 0 < d) (safe : Fields.safe (Indexed.next g) g = true)
    (old : a.low (Indexed.next g) = true) (ok : (arithmetic g a d).Valid p) : g.Valid p := by
  simp only [Fields.safe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at safe
  obtain ⟨⟨bound,claim⟩,premises⟩ := safe
  intro ρ typed hyps
  let n := Indexed.next g
  let q := Term.var (Fields.nameAt n 0).name
  let xs := [quotient a d]
  let σ := Fields.extend p ρ n xs
  have agree : Agree n ρ σ := Fields.unchanged
  have atQ : q.sem p σ = (quotient a d).sem p ρ := by
    apply Prod.ext
    · exact Fields.atFresh (n := n) (i := 0) (xs := xs) (t := quotient a d) rfl
    rfl
  have scalar : ∀ t ∈ xs, Fit p false .MathInt (t.val p ρ) := by
    intro t mem
    cases List.mem_singleton.mp mem
    exact .math
  unfold Term.holds
  rw [← preserved claim agree atQ]
  apply ok σ (Fields.extended typed bound scalar)
  intro t mem
  rcases List.mem_append.mp mem with prior | added
  · obtain ⟨s,inList,rfl⟩ := List.mem_map.mp prior
    unfold Term.holds
    rw [preserved (premises _ inList) agree atQ]
    exact hyps _ inList
  cases List.mem_singleton.mp added
  exact bounded pos old agree atQ

theorem lowered (made : lower g = some h) (ok : h.Valid p) : g.Valid p := by
  unfold lower at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  rename_i checks
  cases Option.some.inj made
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checks
  exact discharged checks.1.1 checks.1.2 checks.2 ok

end Receipts.OrderedReads

#print axioms Receipts.OrderedReads.discharged
#print axioms Receipts.OrderedReads.lowered
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
