import HostMixedObservationExtra
import HostMixedObservationWorkerCycle

/-! Cover the complete cycle driver. No assumption on the child
    count, choice of task, budget or initial lock contents is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex (Start generic)
open Mutex.Accept
variable {q u w : Start} {worker : Raw.Budget} {ops : List Nat}
    {a : Mutex.Act} {m : Mutex.Machine} {r : HostBox.Request emptyObs}

theorem Stable.parent (h : Stable q) (no : q.aux 1 = none) :
    Kept (Relay.Entry.Socket.action p o b q) := by
  simp only [Relay.Entry.Socket.action,no,Option.isSome_none,Bool.false_eq_true,ite_false]
  split
  · rfl
  split
  · cases hit : Relay.Entry.Socket.convert p q with
    | none => rfl
    | some u => exact (h.convert hit).next
  unfold Mutex.Accept.dispatch
  cases hit : Relay.Entry.Socket.offer p o q with
  | none => rfl
  | some pair =>
    obtain ⟨u,w⟩ := pair
    exact h.offer hit

theorem Stable.resumed (h : Stable q) (ok : accepts p = true) (no : q.aux 1 = none) :
    Kept ((Again.system p o b worker).dispatch q) := by
  by_cases limited : Relay.Entry.Socket.action p o worker q = .fault .limit
  · simp only [Again.system,Again.resume,limited]
    cases hit : Again.attempt p b q with
    | none => rfl
    | some a => exact h.again ok hit
  rw [Again.same limited]
  exact h.parent no

theorem cycle (ok : accepts p = true) : Closed (Cycle.driver p o b worker) := by
  apply parentOnly.mpr
  intro q keep no
  cases hit : Cycle.extra p b q with
  | none =>
    rw [Cycle.still hit]
    exact keep.resumed ok no
  | some a =>
    rw [Cycle.taken hit]
    exact keep.extension ok hit

#print axioms Stable.parent
#print axioms Stable.resumed
#print axioms cycle
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
