import TopControl

/-! Relational semantics for wrapper evaluation. A C heap and a Sail
state need not have the same type. Only visible registers and SEE
must agree literally. The relation on hidden state is a parameter. -/
namespace NiuePay.TopControl.Relation
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {α β : Type} {R : α → β → Prop}

structure State (R : α → β → Prop) (c : World α) (s : World β) : Prop where
  regs : c.reg = s.reg
  see : c.see = s.see
  aux : R c.aux s.aux

structure Local (R : α → β → Prop) (c : Frame α) (s : Frame β) : Prop where
  state : State R c.world s.world
  args : c.args = s.args
  answers : c.answers = s.answers
  fault : c.fault = s.fault

inductive Result (R : α → β → Prop) : Outcome α → Outcome β → Prop where
  | ok {c s} (related : State R c s) (x y) : Result R (.ok c x y) (.ok s x y)
  | thrown {c s} (related : State R c s) (e) : Result R (.thrown c e) (.thrown s e)
  | stop {c s} (related : State R c s) : Result R (.stop c) (.stop s)
  | outside (why) : Result R (.outside why) (.outside why)

theorem Result.covered {a b} (h : Result R a b) : Covered a ↔ Covered b := by
  cases h <;> exact Iff.rfl

theorem Local.read {c s} (h : Local R c s) (x : Term) : val c x = val s x := by
  induction x <;> simp_all only [val,h.args,h.answers,h.state.regs,h.fault]

theorem State.write {c s} (h : State R c s) (r : Reg) (v : Nat) :
    State R (c.write r v) (s.write r v) :=
  ⟨by simp only [World.write,h.regs],h.see,h.aux⟩

theorem State.advance {c s} (h : State R c s) (b : Bool) :
    State R (increment b c) (increment b s) := by
  unfold increment
  rw [h.regs]
  apply h.write

theorem evaluate {left : Invoke α} {right : Invoke β}
    (step : ∀ op args c s, State R c s → Result R (left op args c) (right op args s))
    (tree : Tree) {c s} (h : Local R c s) : Result R (eval left tree c) (eval right tree s) := by
  induction tree generalizing c s with
  | ret x y =>
    rw [eval,eval,h.read x,h.read y]
    exact .ok h.state _ _
  | propagate =>
    rw [eval,eval,h.fault]
    exact .thrown h.state _
  | stop => exact .stop h.state
  | outside | discard => exact .outside _
  | reset t ih =>
    rw [eval,eval]
    exact ih ⟨⟨h.state.regs,rfl,h.state.aux⟩,h.args,h.answers,h.fault⟩
  | write r x t ih =>
    rw [eval,eval,h.read x]
    exact ih ⟨h.state.write _ _,h.args,h.answers,h.fault⟩
  | advance b t ih =>
    rw [eval,eval]
    exact ih ⟨h.state.advance _,h.args,h.answers,h.fault⟩
  | unmatched t ih => exact ih h
  | test x y n yes no =>
    rw [eval,eval,h.read x]
    split
    · exact no h
    · exact yes h
  | call op args y n yes no =>
    rw [eval,eval,show val c = val s from funext h.read]
    generalize a : left op (args.map (val s)) c.world = u
    generalize b : right op (args.map (val s)) s.world = v
    have sim := step op (args.map (val s)) c.world s.world h.state
    rw [a,b] at sim
    cases sim with
    | ok matchState x y =>
      apply yes
      exact ⟨matchState,h.args,congrArg (· ++ [(x,y)]) h.answers,h.fault⟩
    | thrown matchState e =>
      apply no
      exact ⟨matchState,h.args,h.answers,rfl⟩
    | stop related => exact .stop related
    | outside why => exact .outside why

def Handlers (R : α → β → Prop) (left : Handler α) (right : Handler β) :=
  ∀ f args c s, State R c s → Result R (left f args c) (right f args s)

theorem programs {left : Handler α} {right : Handler β}
    (h : Handlers R left right) (p : Program) (depth : Nat)
    (proc : Proc) (args : List Nat) {c s} (related : State R c s) :
    Result R (run p left depth proc args c) (run p right depth proc args s) := by
  induction depth generalizing proc args c s with
  | zero => exact .outside .depth
  | succ d ih =>
    rw [run,run]
    refine evaluate ?_ _ ⟨related,rfl,rfl,rfl⟩
    intro op xs u v live
    cases op with
    | inner child => exact ih child xs live
    | outer name => exact h name xs u v live

#print axioms Result.covered
#print axioms Local.read
#print axioms evaluate
#print axioms programs
end NiuePay.TopControl.Relation
