import HostMixedOperations
import HostTaskIdentityLock

/-! The checked residual has the same lock address property from any
    handoff. A successful installation or a closed scheduler is unnecessary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Rounds
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

variable {p : Schema.Program} {a : HostBox.Request emptyObs} {worker : Raw.Budget}
    {t : Mutex.Table} {q w : Mutex.Start} {i tag id j : Nat}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

theorem checkedSlots : SlotDriver (checkedMachine p a worker) :=
  (Transcript.Startup.Guard.operations p a worker a.oracle).slots

theorem checkedCells : CellOps p worker (checkedMachine p a worker) :=
  (Transcript.Startup.Guard.operations p a worker a.oracle).cells

theorem checkedLocated (start : Dispatch.start p a = .handoff q)
    (path : Tasks.Reachable (checkedMachine p a worker) (Tasks.initial a.fid q) (.running t)) :
    Located (checkedMachine p a worker) t :=
  (slotsFromHandoff start checkedSlots path).located checkedCells

theorem checkedAddress (start : Dispatch.start p a = .handoff q)
    (path : Tasks.Reachable (checkedMachine p a worker) (Tasks.initial a.fid q) (.running t))
    (row : t.tasks.read i = some (.live tag w))
    (hit : (checkedMachine p a worker).dispatch w = .withLock id j call) : id = 1 :=
  (checkedLocated start path).address row hit

#print axioms checkedSlots
#print axioms checkedCells
#print axioms checkedLocated
#print axioms checkedAddress
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
