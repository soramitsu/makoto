import HostMixedReceiptBind

/-! Introduce a fresh, arbitrary integer for an outer universal.
    The opening checks both the earlier hypotheses and existing free
    variables in the body. See native_proof/quantifiers.rs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Indexed

def next (g : Obligation) : Nat :=
  g.binders.foldl (fun n v => max n (v.id+1)) 0

def assumeIndex (g : Obligation) : Obligation :=
  match g.claim with
  | .all i .MathInt b =>
    let n := next g
    let v := Fields.nameAt n 0
    if Fields.safe n g && decide (v.name ∉ b.free) then
      match bind i (.var v.name) b with
      | some u => {g with binders := g.binders ++ [v],claim := u}
      | none => g
    else g
  | _ => g

variable [Meaning] {p : Schema.Program} {g : Obligation}

theorem introduced {i : Nat} {b u : Term} (goal : g.claim = .all i .MathInt b)
    (prior : Fields.safe (next g) g = true)
    (free : (Fields.nameAt (next g) 0).name ∉ b.free)
    (made : bind i (.var (Fields.nameAt (next g) 0).name) b = some u)
    (ok : Obligation.Valid p {g with binders := g.binders ++ [Fields.nameAt (next g) 0], claim := u}) : g.Valid p := by
  simp only [Fields.safe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at prior
  obtain ⟨⟨bound,_⟩,stable⟩ := prior
  intro ρ typed hyps
  rw [goal,Term.holdsAll]
  intro d fit
  let v := Fields.nameAt (next g) 0
  let σ := ρ.with v.name d
  have agree : Agree (next g) ρ σ := by
    refine ⟨?_,fun k => by simp [σ,v,Valuation.with,Var.name]⟩
    intro j ty lt
    have ne : Raw.Full.Goal.Name.free j ty ≠ v.name := by
      simp [v,Var.name,Fields.nameAt,show j ≠ (next g) by omega]
    simp only [σ,Valuation.with,if_neg ne]
  have names : ∀ j ty, Raw.Full.Goal.Name.free j ty ∈ b.free →
      σ (.free j ty) = ρ (.free j ty) := by
    intro j ty mem
    have ne : Raw.Full.Goal.Name.free j ty ≠ v.name := by
      intro eq
      rw [eq] at mem
      exact free mem
    simp only [σ,Valuation.with,if_neg ne]
  have value : (Term.var v.name).sem p σ = (d,False) := by
    simp only [Term.sem,σ,Valuation.with,if_true]
  unfold Term.holds
  rw [← replaced made names value]
  apply ok σ
  · intro a mem
    rcases List.mem_append.mp mem with inside | chosen
    · rw [Var.name,← agree.1 _ _ (bound a inside)]
      exact typed _ inside
    cases List.mem_singleton.mp chosen
    change Fit p false .MathInt (σ v.name)
    simpa only [σ,Valuation.with,if_true] using fit
  · intro h mem
    exact (Term.sameHolds (stable _ mem) agree).mp (hyps h mem)

theorem arbitrary (ok : (assumeIndex g).Valid p) : g.Valid p := by
  unfold assumeIndex at ok
  split at ok <;> try exact ok
  rename_i i b goal
  dsimp only at ok
  split at ok <;> try exact ok
  rename_i yes
  split at ok <;> try exact ok
  rename_i u made
  simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
  exact introduced goal yes.1 yes.2 made ok

end Receipts.Indexed

#print axioms Receipts.Indexed.introduced
#print axioms Receipts.Indexed.arbitrary
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
