import HostParentInterleaved
import HostMixedShutdownDrainReached

/-! Recover the paid worker history from an actual replay, then
    use its size to bound every further suffix with the same parent. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
namespace Parent

variable {p : Schema.Program} {f : Func} {body : Raw.Block} {l : Raw.Loop}
    {fd : Int} {cap n : Nat} {v w : Mutex.Start} {c : Raw.Config Raw.Window}
    {s : Store} {worker : Raw.Budget} {m : Mutex.Machine}

open Mutex.Accept.Continuous
open Shutdown Shutdown.Joint
open Shutdown.Joint.Passage.Frontier.ListenerSteps
variable {j u : Signal.Joint} {z : Shutdown.Spans} {k : Nat}
    {level minimum slice : Nat} {caller : Raw.Budget} {o : Heap.Oracle}
    {service : HostBox.Request emptyObs} {xs : List Nat}

variable {turns : List Turn} {added : Nat}

theorem reached (h : Shutdown.Ready p f body z w fd cap n) (src : Shutdown.Layout p f body z)
    (late : 38 ≤ w.ctrl.ticks) (live : j.pool.tasks.read 1 = some (.live 10 w))
    (wide : 4 ≤ slice) (valid : PoolCounter.Valid j.pool)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (hit : Shutdown.Joint.replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (Signal.fresh v) turns = some (j,added)) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let bound := Drain.remaining worker j (turns.map slot) 3
    Holds p j fd cap n ∧ ∀ further u extra,
      Shutdown.Joint.replay p level minimum slice worker m j further = some (u,extra) →
      Holds p u fd cap n ∧ further.length ≤ bound := by
  intro m bound
  have run := recorded Shutdown.Joint.installed hit
  have watch : Drain.Watch p f body z fd cap n j 3 :=
    ⟨Drain.unchanged run,w,live,late,.poll h⟩
  have paid := (run.paid (Shutdown.Joint.rules code entry) (Signal.initial p worker v)).1
  rw [List.nil_append] at paid
  refine ⟨seen watch,?_⟩
  intro further u extra extension
  obtain ⟨holds,_,_,_,_,_,cost⟩ := suffix watch src wide valid code entry paid extension
  exact ⟨holds,Nat.le_trans (Nat.le_add_right ..) cost⟩

#print axioms reached
end Parent
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
