import HostProjectedOptionCall

/-! Read the chosen arm. A conjunction opens the facts of its
    left operand for the right operand. Equality cannot use that rule. -/
namespace Makoto.S1.HostReserve.Projected.OptionCases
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

def path (p : Schema.Program) (f : Func) (E : Goal.Env) : Spec → Bool
  | ⟨.Binary .And x y,_,_⟩ => Applied.operand p f E false x && path p f E y
  | ⟨.Binary .Eq x y,_,_⟩ => Applied.operand p f E false x && final p f E y
  | ⟨.Not x,_,_⟩ => path p f E x
  | e => final p f E e

variable [m : Goal.Meaning]

inductive Checked (p : Schema.Program) (u : Goal.View) : Spec → Prop where
  | test {x : Spec} (safe : Applied.Evaluated p u x) : Checked p u x
  | negate {x : Spec} {ty : Schema.Ty} {sp : Schema.Span} (ok : Checked p u x) :
      Checked p u ⟨.Not x,ty,sp⟩
  | both {x y : Spec} {ty : Schema.Ty} {sp : Schema.Span}
      (left : Applied.Evaluated p u x) (right : (Goal.mean p u x).yes → Checked p u y) :
      Checked p u ⟨.Binary .And x y,ty,sp⟩
  | equal {x y : Spec} {ty : Schema.Ty} {sp : Schema.Span}
      (left : Applied.Evaluated p u x) (right : Applied.Evaluated p u y) :
      Checked p u ⟨.Binary .Eq x y,ty,sp⟩

theorem followed (law : Goal.Follows p m) (source : Inputs f u) (shown : Goal.Shows p ρ E u)
    (hit : path p f E e = true)
    (made : Goal.duties p E S e = some (ds,T)) (base : Duty.Ready p ρ S)
    (ok : Duty.Satisfied p ρ ds) : Checked p u e := by
  induction e using path.induct generalizing S T ds <;>
    simp only [path,Bool.and_eq_true] at hit
  · rename_i ih
    simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨_,_,first,_,tr,_,_,second,rfl,rfl⟩ := made
    obtain ⟨lo,hi⟩ := Duty.splitDuties ok
    obtain ⟨early,done⟩ := Applied.evaluated law source.1 shown hit.1 first base lo
    cases early rfl
    exact .both done fun cond => ih hit.2 second (Duty.assume base
      ((Duty.present shown tr).mpr cond)) hi
  · simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨_,_,first,_,_,second,rfl,rfl⟩ := made
    obtain ⟨lo,hi⟩ := Duty.splitDuties ok
    obtain ⟨early,done⟩ := Applied.evaluated law source.1 shown hit.1 first base lo
    cases early rfl
    exact .equal done (last law source shown hit.2 second base hi)
  · rename_i ih
    rw [Goal.duties] at made
    exact .negate (ih hit made base ok)
  exact .test (last law source shown hit made base ok)

#print axioms followed
end Makoto.S1.HostReserve.Projected.OptionCases
