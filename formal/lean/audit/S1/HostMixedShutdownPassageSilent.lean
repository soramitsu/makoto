import HostMixedShutdownPassageCount

/-! At a reached polling header, an infinite successful run at a
    positive finite cap forces a suffix on which every accept fails.
    This implication needs no assumption about worker scheduling. -/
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

theorem Source.recurring {added : Nat} (src : Source p f body l worker slice)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (parent : Polling.Ready p f body l fd cap total w)
    (positive : 0 < cap) (bounded : cap ≤ EchoCounter.ceiling)
    (freq : Recurring fd w.data.host.tape)
    (live : j.pool.tasks.read 1 = some (.live 10 w)) (valid : PoolCounter.Valid j.pool)
    (hit : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (Signal.fresh v) ks = some (j,added)) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    ∃ n, enough fd cap n total w.data.host.tape = true ∧
    let turns := 5*n+1
    let d := depth worker j (ks.map slot) turns
    ByTurn p level minimum slice worker m j turns ∧
      Height p level minimum slice worker m j d ∧ ¬ Infinite p level minimum slice worker m j ∧
      (complete p level minimum slice worker m d j = true ↔
        before p level minimum slice worker m d j = true) ∧
      (complete p level minimum slice worker m d j = true ↔
        AllReady p level minimum slice worker m j) := by
  obtain ⟨n,horizon⟩ := consume (total := total) (n := cap) positive bounded freq (by omega)
  exact ⟨n,horizon,src.reached code entry parent horizon live valid hit⟩

theorem Source.silent {added : Nat} (src : Source p f body l worker slice)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (parent : Polling.Ready p f body l fd cap total w)
    (positive : 0 < cap) (bounded : cap ≤ EchoCounter.ceiling)
    (live : j.pool.tasks.read 1 = some (.live 10 w)) (valid : PoolCounter.Valid j.pool)
    (hit : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (Signal.fresh v) ks = some (j,added)) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    Infinite p level minimum slice worker m j →
      ∃ i, ∀ k, EchoParent.status (skip k (skip i w.data.host.tape)) (EchoParent.acceptSite fd) < 0 := by
  intro m endless
  have notOften : ¬ Recurring fd w.data.host.tape := by
    intro freq
    obtain ⟨_,_,_,_,none,_⟩ := src.recurring code entry parent positive bounded freq live valid hit
    exact none endless
  obtain ⟨i,zero⟩ := Classical.not_forall.mp notOften
  exact ⟨i,fun k => Int.lt_of_not_ge (fun good => zero ⟨k,good⟩)⟩

#print axioms Source.recurring
#print axioms Source.silent
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
