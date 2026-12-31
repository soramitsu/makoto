import HostProjectedEnsureResult

/-! Postconditions may inspect the result and arbitrary old expressions.
    Follow short-circuit evaluation and require each reached sequence
    selector to lie strictly within its original sequence. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {E : Goal.Env} {ρ : Goal.Valuation} {u : Goal.View}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {b : SpecBinOp}
    {op : MachineOp} {word : IntTy}
def enabled : Spec → Bool
  | ⟨.Local _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.IntMax _,_,_⟩ | ⟨.Bool _,_,_⟩
  | ⟨.Result,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Unit,_,_⟩ => true
  | ⟨.Int s,_,_⟩ => s.toInt?.isSome
  | ⟨.View x,_,_⟩ | ⟨.Lift x,_,_⟩ | ⟨.SeqLen x,_,_⟩ | ⟨.Not x,_,_⟩
  | ⟨.Neg x,_,_⟩ | ⟨.Old x,_,_⟩ => enabled x
  | ⟨.Binary op x y,_,_⟩ => decide (op ≠ .Div ∧ op ≠ .Mod) && enabled x && enabled y
  | ⟨.If e x y,_,_⟩ => enabled e && enabled x && enabled y
  | ⟨.SeqIndex x y,_,_⟩ => enabled x && enabled y
  | ⟨.Machine op _ [x],_,_⟩ => Goal.single op && enabled x
  | ⟨.Machine op _ [x,y],_,_⟩ =>
    decide (op ≠ .Shl ∧ op ≠ .ShlWrap ∧ op ≠ .Shr) && enabled x && enabled y
  | _ => false

variable [Goal.Meaning]

def Safe (p : Schema.Program) (u : Goal.View) : Spec → Prop
  | ⟨.Local _,_,_⟩ | ⟨.IntMin _,_,_⟩ | ⟨.IntMax _,_,_⟩ | ⟨.Bool _,_,_⟩
  | ⟨.Result,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Unit,_,_⟩ => True
  | ⟨.Int s,_,_⟩ => s.toInt?.isSome = true
  | ⟨.View x,_,_⟩ | ⟨.Lift x,_,_⟩ | ⟨.SeqLen x,_,_⟩ | ⟨.Not x,_,_⟩
  | ⟨.Neg x,_,_⟩ => Safe p u x
  | ⟨.Old x,_,_⟩ => Safe p {u with cur := u.old} x
  | ⟨.Binary op x y,_,_⟩ => Safe p u x ∧ (Duty.selects op (Goal.mean p u x) → Safe p u y)
  | ⟨.If e x y,_,_⟩ => Safe p u e ∧
    ((Goal.mean p u e).yes → Safe p u x) ∧ (¬ (Goal.mean p u e).yes → Safe p u y)
  | ⟨.SeqIndex x y,_,_⟩ => Safe p u x ∧ Safe p u y ∧ 0 ≤ (Goal.mean p u y).num ∧
    (Goal.mean p u y).num < ((Goal.mean p u x).children.length : Int)
  | ⟨.Machine op t [x],_,_⟩ => Safe p u x ∧
    (op = .Cast → Data.inRange t (Goal.mean p u x).num = true)
  | ⟨.Machine _ _ [x,y],_,_⟩ => Safe p u x ∧ Safe p u y
  | _ => False

def Read (p : Schema.Program) (E : Goal.Env) (ρ : Goal.Valuation) (u : Goal.View) (e : Spec) :=
  ∀ {S T ds}, Goal.duties p E S e = some (ds,T) →
    T = S ∧ (Duty.Satisfied p ρ ds → Duty.Ready p ρ S → Safe p u e)

theorem unary (shown : Goal.Shows p ρ E u) (one : Read p E ρ u x) :
    Read p E ρ u ⟨.Machine op word [x],ty,sp⟩ := by
  intro S T ds ok
  simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,run,ok⟩ := ok
  obtain ⟨rfl,safe⟩ := one run
  split at ok
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨a,render,rfl,rfl⟩ := ok
    refine ⟨rfl,fun sat ready => ?_⟩
    obtain ⟨left,right⟩ := Duty.splitDuties sat
    have eq : a.val p ρ = Goal.mean p u x := Goal.renders x shown render
    rw [Safe]
    exact ⟨safe left ready,fun _ => eq ▸ Goal.rangeHolds.mp (Duty.owed ready right)⟩
  rename_i plain
  cases ok
  exact ⟨rfl,fun sat ready => by rw [Safe]; exact ⟨safe sat ready,fun eq => (plain eq).elim⟩⟩

#print axioms unary
end Makoto.S1.HostReserve.Projected.Ensure
