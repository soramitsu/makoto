import HostMixedShutdownPassageDepth

/-! At a verified recurrent header, replay all launch outcomes using
    the actual remaining host tape. The turn bound leaves universal
    readiness as a separate finite check at an explicit depth. -/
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

namespace Passage
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

def checked (p : Schema.Program) (worker : Raw.Budget) (slice : Nat) :=
  Capacity.ready p && Polling.check p && suffix p && production p && closing p &&
    Shutdown.Source.check p && decide (0 < worker.steps ∧ 1 < worker.depth) &&
    decide (14 ≤ slice) && Duration.layout p && Duration.clearEntry p

theorem observed {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int}
    (ctx : Context p req r x q addr cap) (ok : checked p worker slice = true) :
    ∃ l, Source p r.parent (Decision.code r x q) l worker slice ∧
      Duration.layout p = true ∧ Duration.clearEntry p = true := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ready,read⟩,extra⟩,calls⟩,close⟩,done⟩,space⟩,wide⟩,layout⟩,entry⟩ := ok
  obtain ⟨z,l,h,loop⟩ := Capacity.inspected ctx ready
  exact ⟨l,⟨⟨z,h⟩,loop,script h loop read,tailOf h loop extra,calls,close,done,space,wide⟩,
    layout,entry⟩

theorem Source.reached {added : Nat} (src : Source p f body l worker slice)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (parent : Polling.Ready p f body l fd cap total w)
    (ok : enough fd cap n total w.data.host.tape = true)
    (live : j.pool.tasks.read 1 = some (.live 10 w)) (valid : PoolCounter.Valid j.pool)
    (hit : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (Signal.fresh v) ks = some (j,added)) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let turns := 5*n+1
    let d := depth worker j (ks.map slot) turns
    ByTurn p level minimum slice worker m j turns ∧
      Height p level minimum slice worker m j d ∧ ¬ Infinite p level minimum slice worker m j ∧
      (complete p level minimum slice worker m d j = true ↔
        before p level minimum slice worker m d j = true) ∧
      (complete p level minimum slice worker m d j = true ↔
        AllReady p level minimum slice worker m j) := by
  intro m turns d
  have law : Duration.ListenerRules p worker m := rules code entry
  have run := recorded installed hit
  have prior := (run.paid law (Signal.initial p worker v)).1
  rw [List.nil_append] at prior
  have active : j.main.cancelled = false := Drain.unchanged run
  have wide : 4 ≤ slice := Nat.le_trans (by decide : 4 ≤ 14) src.wide
  have bound : RouteBound p m w turns := src.route parent ok
  have finished := bound.byTurn code entry wide prior active valid live
  have stop := finished.height code entry wide prior
  refine ⟨finished,stop,stop.stops,?_,?_⟩
  · rw [exactBound installed law prior,exactPrefix installed law prior]
    exact ⟨fun all ks u a hit _ => (all ks u a hit).2,
      fun short ks u a hit => ⟨stop _ _ _ hit,short _ _ _ hit (stop _ _ _ hit)⟩⟩
  rw [exactBound installed law prior]
  exact ⟨fun all ks u a hit => (all ks u a hit).2,
    fun ready ks u a hit => ⟨stop _ _ _ hit,ready _ _ _ hit⟩⟩

#print axioms observed
#print axioms Source.reached
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
