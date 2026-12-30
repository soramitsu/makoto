import HostMixedShutdownPassageEntry

/-! Reset the worker accounts at the two-cell publication, before
    any worker exists. The launch pool is fixed by the checked
    construction. No premise on the subsequent schedule is used. -/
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

variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}

theorem paid (v : Mutex.Start) (job : Constructor.Request) (body : Raw.Block) :
    Signal.Paid p worker (Counter.launch v job body) [] := by
  let t := Counter.launch v job body
  let a := parentAt v job body
  have one : Only t a := alone _
  have size : t.tasks.next = 2 := rfl
  have empty (i : Nat) (lo : 2 ≤ i) (hi : i < t.tasks.next) : False := by omega
  refine ⟨⟨Nat.le_of_eq size.symm,one.2 0 (by decide),⟨a,one.1⟩,
    fun i lo hi => False.elim (empty i lo hi),?_⟩,rfl,fun _ _ => rfl,
    fun i lo hi => False.elim (empty i lo hi)⟩
  intro i lo
  apply one.2
  change t.tasks.next ≤ i at lo
  omega

theorem published (ctx : Context p req r x q addr cap) (source : checked p worker slice = true)
    (lower : Minimum.checked p = true) (good : 0 ≤ descriptor x addr)
    (made : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some job)
    (ok : enough (descriptor x addr) cap n 0 (node req r x q addr y).data.host.tape = true)
    (status : Listener.Positive.Meta) (running : status.cancelled = false) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let j : Signal.Joint := ⟨Counter.launch (node req r x q addr y) job (Decision.code r x q),status⟩
    let turns := 5*n+2
    let d := Drain.depth worker turns
    ByTurn p level minimum slice worker m j turns ∧
      Height p level minimum slice worker m j d ∧ ¬ Infinite p level minimum slice worker m j ∧
      (complete p level minimum slice worker m d j = true ↔
        before p level minimum slice worker m d j = true) ∧
      (complete p level minimum slice worker m d j = true ↔
        AllReady p level minimum slice worker m j) := by
  intro m j turns d
  obtain ⟨l,src,code,entry⟩ := observed ctx source
  let a := parentAt (node req r x q addr y) job (Decision.code r x q)
  have route : RouteBound p m a turns := afterSetup ctx source lower good made mk ok
  have prior : Signal.Paid p worker j.pool [] := paid _ _ _
  have live : j.pool.tasks.read 1 = some (.live 10 a) := rfl
  have valid : PoolCounter.Valid j.pool := ⟨0,PoolCounter.initial _ _ _⟩
  have wide : 4 ≤ slice := Nat.le_trans (by decide : 4 ≤ 14) src.wide
  have bound := route.byTurn code entry wide prior running valid live
  have stop : Height p level minimum slice worker m j d := by
    have small := bound.height code entry wide prior
    have size : j.pool.tasks.next = 2 := rfl
    simpa [depth,size,Drain.depth,d] using small
  have law : Duration.ListenerRules p worker m := rules code entry
  refine ⟨bound,stop,stop.stops,?_,?_⟩
  · rw [exactBound installed law prior,exactPrefix installed law prior]
    exact ⟨fun all ks u a hit _ => (all ks u a hit).2,
      fun short ks u a hit => ⟨stop _ _ _ hit,short _ _ _ hit (stop _ _ _ hit)⟩⟩
  rw [exactBound installed law prior]
  exact ⟨fun all ks u a hit => (all ks u a hit).2,
    fun ready ks u a hit => ⟨stop _ _ _ hit,ready _ _ _ hit⟩⟩

#print axioms paid
#print axioms published
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
