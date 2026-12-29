import TaskSelectionTrace
import TaskTermination

/-! For a machine that finishes within its allowance, every admitted
    prefix has a finite list of decisions that reaches a valid exit.
    Every admitted replay stays within the original allowance. -/
namespace Makoto.S1.Tasks.Selection.Terminal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {Q V F : Type} {m : Machine Q V F} {r u : Pool Q V} {i tag : Nat}
    {a : Action Q V F} {out : State Q V F}

variable [DecidableEq V] {fromState : State Q V F} {resp : Response V F}

variable {xs ys : List (Decision V F)} {mid : State Q V F} {d : Decision V F}

open Bound (finishes)
variable {test : V → Prop} {n : Nat}

theorem left (ok : finishes m test n fromState) (h : Replay m fromState xs out) :
    xs.length ≤ n ∧ finishes m test (n - xs.length) out := by
  induction xs generalizing fromState n with
  | nil => cases empty.mp h; exact ⟨Nat.zero_le _,ok⟩
  | cons d xs ih =>
    obtain ⟨valid,v,go,tail⟩ := cons.mp h
    have step := tick.mpr ⟨d,valid,go⟩
    cases fromState with
    | exit | fault => cases step
    | running r =>
      cases n with
      | zero => contradiction
      | succ n =>
        obtain ⟨le,done⟩ := ih (ok.2 v step) tail
        simpa using And.intro (Nat.succ_le_succ le) done

theorem someExit (ok : finishes m test n fromState) :
    ∃ ds v, ds.length ≤ n ∧ Replay m fromState ds (.exit v) ∧ test v := by
  induction n generalizing fromState with
  | zero =>
    cases fromState with
    | exit v => exact ⟨[],v,Nat.le_refl _,empty.mpr rfl,ok⟩
    | _ => contradiction
  | succ n ih =>
    cases fromState with
    | exit v => exact ⟨[],v,Nat.zero_le _,empty.mpr rfl,ok⟩
    | fault => contradiction
    | running r =>
      obtain ⟨⟨v,move⟩,all⟩ := ok
      obtain ⟨d,valid,hit⟩ := tick.mp move
      obtain ⟨ds,x,bound,go,good⟩ := ih (all v move)
      exact ⟨d::ds,x,Nat.succ_le_succ bound,cons.mpr ⟨valid,v,hit,go⟩,good⟩

theorem finishPrefix (ok : finishes m test n fromState) (pre : Replay m fromState xs out) :
    ∃ ds v, xs.length + ds.length ≤ n ∧ Replay m out ds (.exit v) ∧
      Replay m fromState (xs ++ ds) (.exit v) ∧ test v := by
  obtain ⟨bound,rem⟩ := left ok pre
  obtain ⟨ds,v,steps,exit,good⟩ := someExit rem
  exact ⟨ds,v,by omega,exit,joins pre exit,good⟩

#print axioms left
#print axioms someExit
#print axioms finishPrefix

end Makoto.S1.Tasks.Selection.Terminal
