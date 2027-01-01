import WindowsWorkerSplit

/-! The joiner must reserve before collection, but the worker can
    finish on either side of that reservation. With detach, the second
    operation disposes of the result, regardless of which runs last. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false
variable {V : Type} {k j : Nat} {v : V} {es : List (Event V × Effect V)}

def JoinOrder (j : Nat) (v : V) (es : List (Event V × Effect V)) : Prop :=
  es = [(.reserve j,.keep),(.finish v,.keep),(.collect j,.copy j v)] ∨
  es = [(.finish v,.keep),(.reserve j,.keep),(.collect j,.copy j v)]

def DetachOrder (j : Nat) (v : V) (es : List (Event V × Effect V)) : Prop :=
  es = [(.detach j,.keep),(.finish v,.drop v)] ∨
  es = [(.finish v,.keep),(.detach j,.drop v)]

private theorem same (j : Nat) : (some j == some j) = true :=
  decide_eq_true (show j = j from rfl)

theorem joinOrder (other : k ≠ j) (order : JoinOrder j v es) :
    Run (some {owner := some j}) es none ∧ (∀ a e, (a,e) ∈ es → a ≠ .reserve k) := by
  have take : Run (some {joined := some j, result := some v}) [(.collect j,.copy j v)] none :=
    .cons (by rw [step,same]; rfl) (.nil none)
  constructor
  · rcases order with rfl | rfl
    · exact .cons (t := some {joined := some j}) (by rw [step,same]; rfl) (.cons rfl take)
    · exact .cons (t := some {owner := some j, result := some v}) rfl
        (.cons (by rw [step,same]; rfl) take)
  · intro a e mem self
    subst a
    rcases order with rfl | rfl
    all_goals repeat' first | exact other rfl | cases ‹List.Mem ..›

theorem detachOrder (k : Nat) (order : DetachOrder j v es) :
    Run (some {owner := some j}) es none ∧ (∀ a e, (a,e) ∈ es → a ≠ .reserve k) := by
  constructor
  · rcases order with rfl | rfl
    · exact .cons (t := some {detached := true}) (by rw [step,same]; rfl) (.cons rfl (.nil none))
    · exact .cons (t := some {owner := some j, result := some v}) rfl
        (.cons (by rw [step,same]; rfl) (.nil none))
  · intro a e mem self
    subst a
    rcases order with rfl | rfl
    all_goals repeat' cases ‹List.Mem ..›

#print axioms joinOrder
#print axioms detachOrder
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
