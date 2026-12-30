import HostMixedReceiptInstances

/-! A selected list observation must have an actual integer carrier.
    Its total lookup is an integer both inside the sequence and at
    the prelude's zero default outside the sequence. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Indexed

def intList : Schema.Ty → Bool
  | .Array ty _ | .Slice ty => Fields.scalar ty
  | _ => false

def readable (vs : List Var) : Term → Bool
  | .get ty (.var n) _ => Fields.scalar ty && vs.any (fun v => decide (v.name = n) && intList v.ty)
  | _ => false

variable {p : Schema.Program} {ρ : Valuation} {ty : Schema.Ty} {d : Image}

theorem defaultZero (yes : Fields.scalar ty = true) : default p ty = .int 0 := by
  cases ty <;> first | rfl | contradiction

theorem children (fit : Fit p false ty d) (yes : intList ty = true) :
    ∀ x ∈ d.children, Fit p false .MathInt x := by
  cases fit <;> try contradiction
  all_goals
    rename_i all
    exact fun x m => Fields.numeric (all x m) yes

theorem total {xs : List Image} (z : Int) (known : ∀ x ∈ xs, Fit p false .MathInt x) :
    Fit p false .MathInt (nth (.int 0) xs z) := by
  unfold nth
  split
  · cases h : xs[z.toNat]? with
    | none => exact .math
    | some x => exact known x (List.mem_of_getElem? h)
  exact .math

theorem integerRead [Meaning] {vs : List Var} {t : Term} (typed : Fields.Appropriate p ρ vs)
    (seen : readable vs t = true) : Fit p false .MathInt (t.val p ρ) ∧ ¬t.holds p ρ := by
  unfold readable at seen
  split at seen <;> try contradiction
  simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at seen
  obtain ⟨scalar,v,mem,rfl,list⟩ := seen
  refine ⟨?_,id⟩
  rw [Term.valGet,Term.valVar,defaultZero scalar]
  exact total _ (children (typed v mem) list)

end Receipts.Indexed

#print axioms Receipts.Indexed.defaultZero
#print axioms Receipts.Indexed.children
#print axioms Receipts.Indexed.total
#print axioms Receipts.Indexed.integerRead
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
