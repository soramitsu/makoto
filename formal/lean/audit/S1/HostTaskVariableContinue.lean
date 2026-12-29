import HostTaskVariableShutdown
import HostWorkerRecheck

/-! Compose the checked return path with the positive-limit shutdown.
    Cell construction still runs first. A parked task has no automatic
    continuation here. Its original duty survives. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {q u c : Start} {xs : List Nat} {x : Int} {again : Bool}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Duration
open Rounds (CellOps NoForkOrJoin)
variable {depth minimum slice k : Nat} {worker : Raw.Budget} {act : Mutex.Act}
    {a : HostBox.Request emptyObs}

def finishAt (p : Schema.Program) (depth minimum slice : Nat) (base : Mutex.Machine) :
    Mutex.Machine :=
  let rest := repeatAt p depth minimum slice base
  {rest with dispatch := fun q =>
    if q.ctrl.live.fid == 10 then
      (shutdown p (time depth minimum slice q) q).getD (rest.dispatch q)
    else rest.dispatch q}

theorem untouched (other : q.ctrl.live.fid ≠ 10) :
    (finishAt p depth minimum slice m).dispatch q = m.dispatch q := by
  simp only [finishAt,show (q.ctrl.live.fid == 10) = false from beq_eq_false_iff_ne.mpr other,
    Bool.false_eq_true,if_false,bypass other]

theorem required (site : Again.atPC q = 72) :
    (finishAt p depth minimum slice m).dispatch q = m.dispatch q := by
  simp [finishAt,repeatAt,(pending site).1,(pending site).2]

def bound (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (depth minimum slice : Nat) (m : Mutex.Machine) :=
  Constructor.machine p b o (finishAt p depth minimum slice m)

theorem alternatives :
    let budget := time depth minimum slice q
    let new := (bound p b o depth minimum slice m).dispatch q
    new = (Constructor.machine p b o m).dispatch q ∨
      (shutdown p budget q = some new ∨ restore p budget q = some new) := by
  dsimp only [bound,Constructor.machine,Constructor.driver,Constructor.fallback]
  cases Constructor.make p b q with
  | some => exact .inl rfl
  | none =>
    cases Constructor.wrapper p b q with
    | some => exact .inl rfl
    | none =>
      by_cases fid : q.ctrl.live.fid = 10
      · cases hit : shutdown p (time depth minimum slice q) q with
        | some => exact .inr (.inl (by simp [finishAt,fid,hit]))
        | none =>
          cases got : restore p (time depth minimum slice q) q with
          | none => exact .inl (by simp [finishAt,repeatAt,fid,hit,got])
          | some => exact .inr (.inr (by simp [finishAt,repeatAt,fid,hit,got]))
      exact .inl (untouched fid)

theorem extended (law : ListenerRules p worker (Constructor.machine p b o m)) :
    ListenerRules p worker (bound p b o depth minimum slice m) := by
  apply law.replace
  · intro v other
    simp only [bound,Constructor.machine,Constructor.driver,Constructor.fallback,untouched other]
  intro v _
  exact alternatives.imp_right quiet

open Constructor Constructor.Entry Coverage

def combined (p : Schema.Program) (a : HostBox.Request emptyObs)
    (depth minimum slice : Nat) (worker : Raw.Budget) (k : Nat) (o : Heap.Oracle) :=
  enable p worker (bound p (recap a k).budget o depth minimum slice
    (install p depth minimum slice worker (Clock.renew p a minimum slice worker)))

theorem combinedRules (code : Mutex.Accept.Continuous.Duration.layout p = true) (entry : clearEntry p = true) :
    ListenerRules p worker (combined p a depth minimum slice worker k o) :=
  (extended (waiterRules (a := a) (depth := depth) (minimum := minimum)
    (slice := slice) (k := k) (o := o) code entry)).enableWorker


#print axioms untouched
#print axioms required
#print axioms alternatives
#print axioms extended
#print axioms combinedRules
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
