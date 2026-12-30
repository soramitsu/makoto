import HostMixedShutdownWorkerSingle
import HostMixedShutdownWorkerTerminalEarlier
import HostMixedShutdownWorkerTerminalStops

/-! A single latest route and a single terminal check suffice.
    Every earlier arrival inherits the same arbitrary-word proof. -/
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

variable {y : Int}

def accepts (p : Schema.Program) (worker : Raw.Budget) (n : Nat) (y : Int) (w : Mutex.Start) :=
  (Early.longest p worker n w).any (fun r => Terminal.check p worker y r.1)

theorem finalCheck (law : Duration.ListenerRules p worker m)
    (checked : Terminal.check p worker y a = true) : Ends p worker m a l y := by
  intro delta _ before
  apply stops law
  exact List.all_eq_true.mpr (fun v mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact Terminal.earlier before checked)

theorem accepts.routes (law : Duration.ListenerRules p worker m)
    (ok : accepts p worker n y w = true) :
    ∃ rows, arrivals p worker n w = some rows ∧ Stops p worker m rows y := by
  simp only [accepts,Option.any_eq_true,Prod.exists] at ok
  obtain ⟨a,l,path,checked⟩ := ok
  exact latest path (finalCheck law checked)

#print axioms finalCheck
#print axioms accepts.routes
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
