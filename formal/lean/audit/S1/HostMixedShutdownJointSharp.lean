import HostMixedShutdownJointPublished

/-! A path of n successful transitions excludes every proposed
    search bound at or below n. Combined with the check at n+1
    this witnesses the least sufficient depth. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}


variable {n added : Nat} {service : HostBox.Request emptyObs} {ks : List Turn}

theorem sharp (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (path : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (Signal.fresh v) ks = some (u,added))
    (ok : complete p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (ks.length+1) (Signal.fresh v) = true) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    Closed p level minimum slice worker m (Signal.fresh v) (ks.length+1) ∧
      ∀ n, complete p level minimum slice worker m n (Signal.fresh v) = true ↔ ks.length < n := by
  intro m
  have law : Duration.ListenerRules p worker m := rules code entry
  have start : Signal.Paid p worker (Signal.fresh v).pool [] := Signal.initial p worker v
  have closed := checked code entry ok
  refine ⟨closed,fun n => (exactBound installed law start).trans ⟨?_,?_⟩⟩
  · intro all
    exact (all _ _ _ path).1
  intro bound plan t count hit
  obtain ⟨short,ready⟩ := closed.1 plan t count hit
  exact ⟨by omega,ready⟩

#print axioms sharp
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
