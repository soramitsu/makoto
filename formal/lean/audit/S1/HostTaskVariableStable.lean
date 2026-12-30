import HostTaskVariableService

/-! The listener changes only parent dispatches. Early setup and
    worker calls are exactly those of the supplied continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {q u c : Start} {xs : List Nat} {x : Int} {again : Bool}
    {m : Mutex.Machine} {o : Heap.Oracle}

variable {worker : Raw.Budget} {minimum slice depth : Nat}

theorem inactive (other : q.ctrl.live.fid ≠ 10) : receive p b q = none := by
  simp [receive,eligible,other,guard]

theorem noLaunch (other : q.ctrl.live.fid ≠ 10) : send p b worker q = none := by
  simp [send,atLoop,other,guard]

theorem unchanged (other : q.ctrl.live.fid ≠ 10) :
    (service p depth minimum slice worker m).dispatch q = m.dispatch q := by
  simp [service,inactive other,noLaunch other]


#print axioms inactive
#print axioms noLaunch
#print axioms unchanged
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
