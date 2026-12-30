import HostMixedObservationStable
import HostTaskEchoAgain

/-! Live paths in the ordinary interpreter preserve projected
    tapes, including any number of accept retries. -/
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

theorem live {s t : HostBox.Memory emptyObs} {z : Raw.Config Raw.Window}
    (ok : accepts p = true) (path : Live Raw.machine (generic o) p f b n c s z t)
    (start : memory emptyObs s = s) : memory emptyObs t = t := by
  induction path with
  | here => exact start
  | @more n c z s t d go _ ih =>
    have h := effects emptyObs o ok f s c.live.stack
    have took : effectAt Raw.machine (engine emptyObs o) p f s c.live.stack = .ok d := go.1
    rw [start,took] at h
    have eq : d = changed emptyObs d := by simpa only [answer,Except.ok.injEq] using h
    exact ih (congrArg (fun x : HostBox.Change emptyObs => x.data) eq.symm)

theorem Stable.moved (h : Stable q) (ok : accepts p = true)
    (step : Again.Moved b p ops q u) : Stable u := by
  obtain ⟨f,_,path⟩ := step.actual
  have go := live ok (path grant) (congrArg (fun x : Start => x.data) h.fixed)
  exact congrArg (fun x : HostBox.Memory emptyObs => x.host.tape) go

theorem Stable.ordinary (h : Stable q) (ok : accepts p = true)
    (step : Again.ordinary b p ops q = some u) : Stable u :=
  h.moved ok (Again.moved step)

theorem Stable.nextCopy (h : Stable q) (ok : accepts p = true)
    (step : Again.nextCopy p b q = some u) : Stable u := by
  obtain ⟨_,nonempty,path⟩ := Again.nextIff.mp step
  exact h.moved ok (path.path nonempty)

#print axioms live
#print axioms Stable.moved
#print axioms Stable.ordinary
#print axioms Stable.nextCopy
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
