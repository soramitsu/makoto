import LoanControlStack

namespace Makoto.S1.Control
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {S Op C V : Type} {m : Model S Op C V} {o : Nat → C}
  {a : Tree Op} {s : S} {i n : Nat} {r : Done S V}

theorem simulation (k : List (Cont Op)) (exec : eval m o n a s i = some r) :
    Path (tick m o) (.enter a k s i) (.unwind r k) := by
  induction n generalizing a s i r k with
  | zero => simp [eval] at exec
  | succ n ih =>
    cases a with
    | skip =>
      simp [eval] at exec
      subst r
      exact .one rfl
    | jump b d =>
      simp [eval] at exec
      subst r
      exact .one rfl
    | stop j =>
      cases j with
      | none =>
        simp [eval] at exec
        subst r
        exact .one rfl
      | some j =>
        cases hr : m.result j s <;> simp [eval,hr] at exec
        subst r
        exact .one (by simp [tick,hr])
    | run ops =>
      cases h : m.run (o i) ops s <;> simp [eval,h] at exec
      subst r
      exact .one (by simp [tick,h])
    | branch j yes no =>
      cases h : m.test j s <;> simp [eval,h] at exec
      exact .next (by simp [tick,h]) (ih k exec)
    | seq a b =>
      cases left : eval m o n a s i with
      | none => simp [eval,left] at exec
      | some u =>
        refine .next rfl ((ih (.block b::k) left).thenDo ?_)
        obtain ⟨e,t,j⟩ := u
        cases e with
        | normal =>
          simp [eval,left] at exec
          exact .next rfl (ih k exec)
        | ret v | jump b d =>
          simp [eval,left] at exec
          subst r
          exact .one rfl
    | loop hd slot a =>
      cases head : m.run (o i) hd s with
      | none => simp [eval,head] at exec
      | some t =>
        cases test : m.test slot t with
        | none => simp [eval,head,test] at exec
        | some cond =>
          cases cond with
          | false =>
            simp [eval,head,test] at exec
            subst r
            exact .one (by simp [tick,head,test])
          | true =>
            cases run : eval m o n a t (i+1) with
            | none => simp [eval,head,test,run] at exec
            | some u =>
              refine .next (by simp [tick,head,test]) ((ih (.restart hd slot a::k) run).thenDo ?_)
              obtain ⟨e,w,j⟩ := u
              cases e with
              | normal =>
                simp [eval,head,test,run] at exec
                exact .next rfl (ih k exec)
              | ret v =>
                simp [eval,head,test,run] at exec
                subst r
                exact .one rfl
              | jump b d =>
                cases d with
                | succ d =>
                  cases b <;> simp [eval,head,test,run] at exec <;> subst r <;> exact .one rfl
                | zero =>
                  cases b with
                  | true =>
                    simp [eval,head,test,run] at exec
                    subst r
                    exact .one rfl
                  | false =>
                    simp [eval,head,test,run] at exec
                    exact .next rfl (ih k exec)

/-- Every reachable configuration terminates in the same satisfying state.
This statement uses neither a recursion bound nor an execution premise. -/
theorem stack_sound {q : Post S V} (valid : pre m a q s) (o : Nat → C) (i : Nat) :
    ∃ r : Done S V, q r.label r.state ∧
      ∀ z, Path (tick m o) (.enter a [] s i) z → Path (tick m o) z (.unwind r []) ∧
        (z = .unwind r [] ∨ ∃ y, tick m o z = some y ∧ Path (tick m o) y (.unwind r [])) := by
  obtain ⟨out,goal,k,exec⟩ := sound (o := o) (i := i) valid
  have trace := simulation [] (exec k (Nat.le_refl _))
  exact ⟨out,goal,fun _ path => ⟨trace.resume rfl path,trace.progress rfl path⟩⟩

#print axioms simulation
#print axioms stack_sound
end Makoto.S1.Control
