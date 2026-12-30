import HostMixedObservationWorker
import HostTaskEchoSpent
import HostTaskCycleDriver

/-! The two parent extensions cannot intercept a worker action.
    Projected closure of the full driver reduces exactly to its
    parent route. No frame or source assumption is required. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex (Start)
open Mutex.Accept
variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {n : Nat}
    {q w : Start} {o : Heap.Oracle}
variable {service : Raw.Budget}

theorem workerCycle (h : Stable q) (active : (q.aux 1).isSome = true) :
    Kept ((Cycle.driver p o b service).dispatch q) := by
  have ordinary : Relay.Entry.Socket.action p o service q ≠ .fault .limit := by
    intro stopped
    rw [(parentLimit.mp stopped).1] at active
    contradiction
  have no : Cycle.extra p b q = none := by
    cases hit : Cycle.extra p b q with
    | none => rfl
    | some a =>
      have limit := Cycle.exhausted (o := o) (worker := service) hit
      rw [Again.same ordinary] at limit
      exact False.elim (ordinary limit)
  rw [Cycle.still no,Again.same ordinary]
  exact worker h active

theorem parentOnly : Closed (Cycle.driver p o b service) ↔
    ∀ q, Stable q → q.aux 1 = none → Kept ((Cycle.driver p o b service).dispatch q) := by
  rw [closed]
  refine ⟨fun h q keep _ => h q keep,?_⟩
  intro parent q keep
  cases atOne : q.aux 1 with
  | none => exact parent q keep atOne
  | some v => exact workerCycle keep (by rw [atOne]; rfl)

#print axioms workerCycle
#print axioms parentOnly
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
