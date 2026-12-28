import HostTaskCost
import HostTaskRun

/-! Meter a fork, two calls, delivery, a join and both returns.
    A refused spawn omits both the worker and the join. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Pair
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {obs : Obs} {left right : Input} {x y : Answer}
  {parent child : Answer → Prop}

open Tasks.Bound

def ceiling (left right : Input) : Nat := left.fuel + right.fuel + 10

def price (left right : Input) : Price Pc where
  task
    | .fork => ceiling left right
    | .child => right.fuel + 4
    | .parent none => left.fuel + 4
    | .parent (some _) => left.fuel + 5
    | .waiting .. => 2
    | _ => 1
  resume
    | .parent (some _) => 2
    | _ => 1

variable [DecidableEq (Payload obs)]

theorem sufficient :
    paid (driver left right obs) (invariant parent child obs) (price left right) := by
  constructor
  · intro pc r
    cases pc <;> try exact Nat.le_refl _
    case parent id => cases id <;> exact Nat.le_refl _
  · intro t pc h
    cases pc with
    | fork =>
      refine ⟨by simp [price,ceiling],?_,fun _ => ?_⟩ <;>
        simp only [price,ceiling] <;> omega
    | parent id =>
      cases id <;> simp only [price,driver] <;> omega
    | child => simp only [price,driver]; omega
    | waiting =>
      refine ⟨Nat.zero_lt_succ _,?_⟩
      intro v
      cases v <;> exact Nat.lt_succ_self _
    | result | done | bad => exact ⟨Nat.zero_lt_succ _,trivial⟩

theorem complete (l : certified p obs left parent) (r : certified p obs right child) :
    finishes (machine p (driver left right obs))
      ((invariant parent child obs).result 0) (ceiling left right) (Tasks.initial 0 (.task .fork)) :=
  termination (q := Pc.fork) (tag := 0) (obligations l r) sufficient rfl (fun _ h => h)

theorem existsExit (l : certified p obs left parent) (r : certified p obs right child) :
    ∃ x y, Tasks.Reachable (machine p (driver left right obs))
      (Tasks.initial 0 (.task .fork)) (.exit (.done x y)) ∧
        parent x ∧ ∀ v, y = some v → child v := by
  obtain ⟨v,path,ok⟩ := reaches (complete l r)
  cases v with
  | done x y => exact ⟨x,y,path,ok.2⟩
  | offer => contradiction
  | result => exact False.elim (by have : 0 = 1 := ok.1; contradiction)

#print axioms complete
#print axioms existsExit
end Makoto.S1.HostReserve.VC.Scheduled.Pair
