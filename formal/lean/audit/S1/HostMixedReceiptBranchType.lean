import HostMixedReceiptComponents

/-! Restrict conditional projections to integers from the actual
    decoded binders, record layout and arithmetic operations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Choice

def integer (p : Schema.Program) (vs : List Var) : Term → Bool
  | .int _ | .neg _ | .bin .add _ _ | .bin .sub _ _ | .bin .mul _ _ | .len _ => true
  | .var n => vs.any (fun v => decide (v.name = n) && Fields.scalar v.ty)
  | t => Fields.observes p vs t

def allowed (p : Schema.Program) (vs : List Var) : Term → Bool
  | .ite _ a b => integer p vs a && integer p vs b
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {vs : List Var} {t : Term}

theorem typed (fit : Fields.Appropriate p ρ vs) (seen : integer p vs t = true) :
    Fit p false .MathInt (t.val p ρ) := by
  unfold integer at seen
  split at seen
  · exact .math
  · exact .math
  · exact .math
  · exact .math
  · exact .math
  · exact .math
  · simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at seen
    obtain ⟨v,mem,rfl,number⟩ := seen
    exact Fields.numeric (fit _ mem) number
  exact Fields.valid fit seen

theorem observed (fit : Fields.Appropriate p ρ vs) (seen : allowed p vs t = true) :
    Fit p false .MathInt (t.val p ρ) ∧ ¬t.holds p ρ := by
  unfold allowed at seen
  split at seen <;> try contradiction
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp seen
  refine ⟨?_,id⟩
  rw [Term.valIte]
  split
  · exact typed fit a
  exact typed fit b

end Receipts.Choice

#print axioms Receipts.Choice.typed
#print axioms Receipts.Choice.observed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
