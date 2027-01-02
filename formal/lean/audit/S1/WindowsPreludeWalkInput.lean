import WindowsPreludeTypedWalk

/-! Calls in the prefix can consume the input. Advancing to the
    spawn preserves the typed store and answer tape. The two input
    cursors still agree for the remaining read allowance. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Prefix (Agree debit drop)

variable {p : Schema.Program} {b : Raw.Budget} {f : Func} {n m : Nat} {early : Tape}
    {start cfg : Raw.Config Raw.Window} {s t : Calls.State} {i : Calls.Oracle}

theorem cost (p : Schema.Program) (spine : Raw.Spine Raw.Window) :
    debit p spine ≤ 1 := by
  unfold Prefix.debit
  split
  · split
    · unfold Prefix.charge
      split
      · split <;> decide
      · decide
    · decide
  · decide

theorem walkInput (ok : walk p f b n start s = some (early,cfg,t))
    (same : Agree (n + m) s.input i) :
    ∃ used ≤ n, t.input = drop used s.input ∧
      Agree m t.input (drop used i) ∧
      walk p f b n start {s with input := i} = some (early,cfg,{t with input := drop used i}) := by
  induction n generalizing start s early i with
  | zero =>
    simp only [walk,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    rw [Nat.zero_add] at same
    exact ⟨0,Nat.le_refl _,(Prefix.drop_zero _).symm,by rwa [Prefix.drop_zero],
      by rw [Prefix.drop_zero]; rfl⟩
  | succ n ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    rename_i d effect
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,decide_eq_true_eq,Prod.exists,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,⟨shape,step,result⟩,xs,_,_,more,rfl,rfl,rfl⟩ := ok
    let h := debit p start.live.stack
    have le : h ≤ 1 := cost _ _
    have hit := Prefix.effectInput effect (same.mono (by change h ≤ _; omega))
    have rest : Agree (n + m) d.data.input (drop h i) := by
      rw [Prefix.consumed effect]
      exact Prefix.agree_drop (same.mono (by change h + _ ≤ _; omega))
    obtain ⟨j,short,passed,tail,next⟩ := ih more rest
    rw [Prefix.consumed effect,Prefix.drop_comp] at passed
    rw [Prefix.drop_comp] at tail next
    refine ⟨h+j,by omega,passed,tail,?_⟩
    rw [walk,hit]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true,decide_eq_true_eq,Prod.exists,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq]
    exact ⟨(),⟨shape,step,result⟩,xs,_,_,next,rfl,rfl,rfl⟩

#print axioms cost
#print axioms walkInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
