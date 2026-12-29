import HostTaskRoundRetain
import HostTaskRoundTally

/-! Account separately for parent denials and the actual
    atomic actions of selected workers. Keep the scheduler choices
    in the derivation so intermediate increments can be checked. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

variable {a : HostBox.Request emptyObs} {ds : History} {es : List Event} {k : Nat}

inductive Charges (m : Mutex.Machine) :
    Mutex.Table → History → List Event → Mutex.Table → Nat → Prop where
  | stop {r : Mutex.Table} {ds : History} : Charges m r ds [] r 0
  | parent {r t u : Mutex.Table} {ds : History} {yes : Bool} {missed k : Nat} {es : List Event}
      (step : round m r (ending ⟨0,0,0⟩ ds) yes missed = some t)
      (rest : Charges m t (ds ++ [(yes,missed)]) es u k) :
      Charges m r ds (.parent yes missed :: es) u k
  | worker {r t u : Mutex.Table} {ds : History} {i k : Nat} {es : List Event}
      (step : WorkerMove m r t i) (rest : Charges m t ds es u k) :
      Charges m r ds (.worker i :: es) u (workerAdds m r i + k)

def denials : List Event → Nat
  | [] => 0
  | .parent yes _ :: es => (if yes then 0 else 1) + denials es
  | .worker _ :: es => denials es

def turns : List Event → Nat
  | [] => 0
  | .parent .. :: es => turns es
  | .worker _ :: es => 1 + turns es

theorem charged (hit : runMix m r ds es = some t) : ∃ k, Charges m r ds es t k := by
  induction es generalizing r ds with
  | nil =>
    cases hit
    exact ⟨0,.stop⟩
  | cons e es ih =>
    cases e with
    | parent yes missed =>
      obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨k,path⟩ := ih rest
      exact ⟨_,.parent first path⟩
    | worker i =>
      obtain ⟨_,first,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨k,path⟩ := ih rest
      exact ⟨_,.worker (selectedWorker first) path⟩

theorem Charges.trace (path : Charges m r ds es t k) : Mixed m r ds es t := by
  induction path with
  | stop => exact .stop
  | parent step _ ih => exact .parent (issued step) ih
  | worker step _ ih => exact .worker step ih

theorem Charges.bound (path : Charges m r ds es t k) : k ≤ turns es := by
  induction path with
  | stop => exact Nat.le_refl _
  | parent _ _ ih => exact ih
  | worker _ _ ih =>
    apply Nat.add_le_add _ ih
    unfold workerAdds
    split
    · unfold addCount
      split <;> decide
    · decide

theorem Charges.value (path : Charges (fullDriver p a) r ds es t k) (initial : Counter r n) :
    Counter t (n + denials es + k) := by
  induction path generalizing n with
  | stop => exact initial
  | parent step _ ih =>
    rw [denials,← Nat.add_assoc]
    exact ih (roundCounter step initial)
  | worker step _ ih =>
    have got := ih (step.counter initial)
    rw [denials,← Nat.add_assoc,Nat.add_right_comm n]
    exact got


#print axioms charged
#print axioms Charges.trace
#print axioms Charges.bound
#print axioms Charges.value
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
