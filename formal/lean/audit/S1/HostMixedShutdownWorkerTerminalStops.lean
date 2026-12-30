import HostMixedShutdownWorkerTerminalCheck

/-! The finite list of possible arrivals suffices. Each accepted
    continuation covers every U64 result of the atomic increment. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Workers
open Mutex.Accept Mutex.Accept.Continuous
variable {p : Schema.Program} {worker : Raw.Budget} {m : Mutex.Machine}
    {w : Mutex.Start} {y : Int} {n : Nat} {rows : List Continuous.Counter}

theorem stops (law : Duration.ListenerRules p worker m)
    (ok : rows.all (Continuous.Terminal.check p worker y) = true) :
    Stops p worker m rows y := by
  intro e mem old valid
  obtain ⟨g,code,sp,z,r,done⟩ :=
    Continuous.Terminal.checked (List.all_eq_true.mp ok e mem)
  exact r.dispatch done law valid

def completed (p : Schema.Program) (worker : Raw.Budget) (n : Nat) (y : Int)
    (w : Mutex.Start) : Bool :=
  (arrivals p worker n w).any (fun xs => xs.all (Continuous.Terminal.check p worker y))

theorem completes (law : Duration.ListenerRules p worker m)
    (waiter : y = 0 ∨ y = 1) (inside : Duration.InWorker w)
    (ok : completed p worker n y w = true) :
    Duty p worker m w := by
  simp only [completed,Option.any_eq_true] at ok
  obtain ⟨xs,hit,accepted⟩ := ok
  exact allArrivals law waiter inside hit (stops law accepted)

#print axioms stops
#print axioms completes
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Workers
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
