import HostProjectedAppliedOperand

/-! Both eager and short-circuited operators use the facts in
    scope at each operand. A newly asserted hypothesis about the
    return of an application cannot justify a later operand. -/
namespace Makoto.S1.HostReserve.Projected.Applied
open Schema Raw Full
open Goal.WindowsMeaning
open Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {ρ : Goal.Valuation} {u : Goal.View}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {xs : List Spec} {i : Nat}
    {g : SpecFn} {term : Goal.Term} {ts : List Goal.Term} {b : SpecBinOp}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {m : Goal.Meaning}

def active (p : Schema.Program) (f : Func) (E : Goal.Env) : Spec → Bool
  | ⟨.Binary b x y,_,_⟩ =>
    decide (b ≠ .Div ∧ b ≠ .Mod) && operand p f E false x && operand p f E true y
  | x => operand p f E true x

variable [m : Goal.Meaning]

inductive Reads (p : Schema.Program) (u : Goal.View) : Spec → Prop where
  | simple {e : _} (ok : Ensure.Reads p u e) : Reads p u e
  | term {e : _} (ok : Evaluated p u e) : Reads p u e
  | binary {b : SpecBinOp} {x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} (legal : b ≠ .Div ∧ b ≠ .Mod) (left : Evaluated p u x)
      (right : Duty.selects b (Goal.mean p u x) → Evaluated p u y) :
      Reads p u ⟨.Binary b x y,ty,sp⟩

theorem pair (law : Goal.Follows p m) (source : Inputs f u)
    (shown : Goal.Shows p ρ E u) (legal : b ≠ .Div ∧ b ≠ .Mod)
    (one : operand p f E false x = true) (two : operand p f E true y = true)
    (made : Goal.duties p E S ⟨.Binary b x y,ty,sp⟩ = some (ds,T))
    (base : Duty.Ready p ρ S) (sat : Duty.Satisfied p ρ ds) :
    Reads p u ⟨.Binary b x y,ty,sp⟩ := by
  simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at made
  obtain ⟨_,_,first,made⟩ := made
  have left := evaluated law source shown one first base
  split at made
  case h_1 | h_2 =>
    simp only [Prod.exists,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨_,tr,_,_,second,rfl,rfl⟩ := made
    obtain ⟨lo,hi⟩ := Duty.splitDuties sat
    obtain ⟨early,done⟩ := left lo
    cases early rfl
    exact .binary legal done fun condition => (evaluated law source shown two second
      (Duty.assume base ((Duty.present shown tr).mpr condition)) hi).2
  · simp only [Prod.exists,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨_,tr,_,_,second,rfl,rfl⟩ := made
    obtain ⟨lo,hi⟩ := Duty.splitDuties sat
    obtain ⟨early,done⟩ := left lo
    cases early rfl
    exact .binary legal done fun no => (evaluated law source shown two second
      (Duty.assume base (Goal.Term.holdsNot.mpr fun c => no ((Duty.present shown tr).mp c))) hi).2
  · exact (legal.1 rfl).elim
  · exact (legal.2 rfl).elim
  simp only [Prod.exists,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,second,rfl,rfl⟩ := made
  obtain ⟨lo,hi⟩ := Duty.splitDuties sat
  obtain ⟨early,done⟩ := left lo
  cases early rfl
  exact .binary legal done fun _ => (evaluated law source shown two second base hi).2

#print axioms pair
end Makoto.S1.HostReserve.Projected.Applied
