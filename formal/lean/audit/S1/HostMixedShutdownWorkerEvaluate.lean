import HostMixedShutdownWorkerDepth
import HostMixedShutdownWorkerLatestExit

/-! Every successful retirement test can be reproduced at a depth
    computed from the remaining worker budget. A failure at this depth
    rules out every possible choice of the lock search bound. -/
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

def evaluate (p : Schema.Program) (worker : Raw.Budget) (y : Int) (w : Mutex.Start) :=
  accepts p worker (Early.allowance worker w) y w

theorem evaluated :
    evaluate p worker y w = true ↔ ∃ n, accepts p worker n y w = true := by
  constructor
  · exact fun ok => ⟨_,ok⟩
  rintro ⟨n,ok⟩
  simp only [evaluate,accepts,Option.any_eq_true,Prod.exists] at ok ⊢
  obtain ⟨a,l,path,checked⟩ := ok
  exact ⟨a,l,Early.enough path,checked⟩

theorem exactLocks (ok : evaluate p worker y w = true) :
    ∃ l, 24*l ≤ worker.steps - w.ctrl.ticks ∧
      ∀ n, accepts p worker n y w = true ↔ l ≤ n := by
  simp only [evaluate,accepts,Option.any_eq_true,Prod.exists] at ok
  obtain ⟨a,l,path,checked⟩ := ok
  obtain ⟨_,room,again⟩ := Early.exactDepth path
  unfold Early.allowance at room
  refine ⟨l,by omega,?_⟩
  intro k
  simp only [accepts,Option.any_eq_true,Prod.exists]
  constructor
  · rintro ⟨b,j,other,_⟩
    cases Option.some.inj (path.symm.trans (Early.enough other))
    exact (Early.exactDepth other).1
  exact fun enough => ⟨a,l,again k enough,checked⟩

#print axioms evaluated
#print axioms exactLocks
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
