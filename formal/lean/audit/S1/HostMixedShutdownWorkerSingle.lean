import HostMixedShutdownWorkerAllClocks
import HostMixedShutdownPassageBalanceRoutes

/-! The longest route reaches one final state. To justify every
    lock branch it suffices to check at most 2*l + 1 exit times. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Workers
open Mutex.Accept
open Continuous.Early (Covers longest atomic prior)
variable {n d l : Nat} {a : Continuous.Counter} {w : Mutex.Start}

variable {y : Int} {child : Mutex.Start}

def Ends (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (a : Continuous.Counter) (l : Nat) (y : Int) :=
  ∀ delay, delay ≤ 2*l → delay ≤ a.before.ctrl.ticks →
    Stops p worker m [Early.atomic delay a] y

theorem latest (hit : longest p worker n w = some (a,l)) (stop : Ends p worker m a l y) :
    ∃ rows, arrivals p worker n w = some rows ∧ Stops p worker m rows y := by
  obtain ⟨rows,ran,cover⟩ := allClocks (Nat.zero_le _) hit
  have same : Early.start 0 w = w := by simp [Early.start,Early.prior]
  rw [same] at ran
  refine ⟨rows,ran,?_⟩
  intro e mem
  obtain ⟨delay,_,limit,paid,rfl⟩ := cover e mem
  exact stop delay (by omega) paid _ (by simp)

#print axioms latest
end Workers

namespace Passage.Frontier.ListenerSteps.Balance
open Mutex.Accept
variable {cap : Nat} {child : Mutex.Start}

def Last (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (cap : Nat) (child : Mutex.Start) :=
  ∀ w, Duration.activate p worker child = some w →
    ∃ n a l, Early.longest p worker n w = some (a,l) ∧ Workers.Ends p worker m a l (waiter cap)

theorem Last.routed (last : Last p worker m cap child) : Routed p worker m cap child := by
  intro w active
  obtain ⟨n,_,_,hit,stop⟩ := last w active
  exact ⟨n,Workers.latest hit stop⟩

#print axioms Last.routed
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
