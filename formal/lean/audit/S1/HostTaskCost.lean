import HostTaskSound
import TaskTermination

/-! A task driver can pay for a call with its requested fuel and the
    allowance of the continuation. The result depends on the budgets
    requested at runtime and covers every admissible combination of
    scheduler, host and allocation decisions. -/
namespace Makoto.S1.HostReserve.VC.Scheduled
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {Q V : Type} {p : Schema.Program} {obs : Obs} {q : Q} {tag : Tasks.Tag}

variable {D : Driver Q V obs} {S : Spec Q V} {f : Func} {b : Raw.Budget}
  {c : Control} {s : State} {n : Nat} {limit : Bool}

open Tasks.Bound

structure Price (Q : Type) where
  task : Q → Nat
  resume : Q → Nat

def amount (w : Price Q) : Frame Q → Nat
  | .task q => w.task q
  | .active q _ _ n _ _ => w.resume q + n + 2
  | .delivered q _ => w.resume q + 1
  | .failed _ => 1

variable {w : Price Q} [DecidableEq V]

def paid (D : Driver Q V obs) (S : Spec Q V) (w : Price Q) :=
  (∀ q r, w.task (D.resume q r) ≤ w.resume q) ∧
  ∀ tag q, S.frame tag q → 0 < w.task q ∧
    match D.issue q with
    | .call a => w.resume q + a.fuel + 2 < w.task q
    | .schedule op => spends (normal D) w.task q op

theorem sameCost {op : Tasks.Action Q V Raw.Full.Fault} :
    spends (machine p D) (amount w) (.task q) (suspend op) ↔
      spends (normal D) w.task q op := by
  cases op <;> try rfl
  case atomic _ _ op => cases op <;> rfl

omit [DecidableEq V] in
theorem startCost {a : Input} :
    amount w (start p q a) ≤ w.resume q + a.fuel + 2 := by
  unfold start
  split
  · rw [amount]; omega
  · split <;> rw [amount] <;> omega

omit [DecidableEq V] in
theorem updateCost {d : X Change} :
    amount w (update p q f b n c d) < w.resume q + (n+1) + 2 := by
  cases d <;> simp only [update] <;> (repeat' split) <;> rw [amount] <;> omega

theorem localBound (cost : paid D S w) : ranked (machine p D) (spec p D S) (amount w) := by
  intro t frame inv
  change holds p D S t frame at inv
  change _ ∧ spends _ _ _ (dispatch p D frame)
  cases frame with
  | failed => contradiction
  | delivered q r => exact ⟨Nat.zero_lt_succ _,Nat.lt_succ_of_le (cost.1 q r)⟩
  | task q =>
    obtain ⟨pos,allow⟩ := cost.2 t q inv
    refine ⟨pos,?_⟩
    rw [dispatch]
    cases issued : D.issue q <;> rw [issued] at allow
    · exact sameCost.mpr allow
    · exact Nat.lt_of_le_of_lt startCost allow
  | active q f b fuel c s =>
    refine ⟨Nat.zero_lt_succ _,?_⟩
    cases fuel with
    | zero => exact Nat.lt_succ_self _
    | succ n =>
      rw [dispatch]
      split
      · simp only [spends,amount]; omega
      · exact fun _ _ => updateCost

theorem termination (valid : rules p D S) (cost : paid D S w)
    (entry : S.frame tag q) (empty : Empty S.permits q) :
    finishes (machine p D) (S.result tag) (w.task q) (Tasks.initial tag (.task q)) :=
  Tasks.Bound.terminates (s := spec p D S) (pay := amount w) (localBound cost) (sound valid entry empty)

#print axioms termination
end Makoto.S1.HostReserve.VC.Scheduled
