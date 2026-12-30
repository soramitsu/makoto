import HostMixedShutdownJointCriterion
import HostMixedShutdownJointPublished

/-! Specialize the dynamic search criterion to the installed service.
    Every infinite schedule has actual replay prefixes with arbitrarily
    many listener turns, including routed park and wake requests. -/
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

theorem recurring {states : Nat → Signal.Joint}
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (start : states 0 = Signal.fresh v)
    (path : ∀ i, ∃ now k, step p level minimum slice worker m (states i) now k =
      some (states (i+1))) (n : Nat) :
    ∃ ks added, replay p level minimum slice worker m (Signal.fresh v) ks =
        some (states (n * (worker.steps+1)),added) ∧
      Run p level minimum slice worker m (Signal.fresh v) ks
        (states (n * (worker.steps+1))) added ∧
      ks.length = n * (worker.steps+1) ∧ n ≤ (ks.map slot).count 1 := by
  obtain ⟨ks,added,len,hit⟩ := initialSegment path (n * (worker.steps+1))
  rw [start] at hit
  have run := recorded origin hit
  refine ⟨ks,added,hit,run,len,?_⟩
  have cap := run.total law
  rw [len] at cap
  exact Nat.le_of_mul_le_mul_right cap (Nat.succ_pos _)

theorem installedDepth (code : Duration.layout p = true) (entry : Duration.clearEntry p = true) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    (∃ n, complete p level minimum slice worker m n (Signal.fresh v) = true) ↔
      AllReady p level minimum slice worker m (Signal.fresh v) ∧
      ¬ Infinite p level minimum slice worker m (Signal.fresh v) :=
  someDepth installed (rules code entry) (Signal.initial p worker v)

theorem closedDepth (code : Duration.layout p = true) (entry : Duration.clearEntry p = true) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    (∃ n, Closed p level minimum slice worker m (Signal.fresh v) n) ↔
      AllReady p level minimum slice worker m (Signal.fresh v) ∧
      ¬ Infinite p level minimum slice worker m (Signal.fresh v) := by
  intro m
  have law : Duration.ListenerRules p worker m := rules code entry
  have prior : Signal.Paid p worker (Signal.fresh v).pool [] := Signal.initial p worker v
  rw [← someDepth installed law prior]
  constructor
  · rintro ⟨n,closed⟩
    exact ⟨n,(exactBound installed law prior).mpr closed.1⟩
  rintro ⟨n,ok⟩
  exact ⟨n,checked code entry ok⟩

#print axioms recurring
#print axioms installedDepth
#print axioms closedDepth
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
