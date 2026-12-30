import HostMixedShutdownPassageStep

/-! Count only listener selections. Every continuation with at
    least that many selections has entered the checked drain,
    regardless of the placement of worker turns or notifications. -/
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

variable {added : Nat}

def ByTurn (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) (n : Nat) :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    n ≤ (ks.map slot).count 1 → Drain.Settled p u

theorem settled (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) (prior : Signal.Paid p worker j.pool xs)
    (done : Drain.Settled p j)
    (hit : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j ks = some (u,added)) :
    Drain.Settled p u := by
  induction ks generalizing j xs added with
  | nil => cases hit;exact done
  | cons head ks ih =>
    obtain ⟨now,k⟩ := head
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨v,first,_,cost,last,rfl,rfl⟩ := hit
    have paid := ((event first).paid (rules code entry) prior).1
    exact ih paid (done.kept wide code entry prior first) last

theorem RouteBound.byTurn (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) (prior : Signal.Paid p worker j.pool xs)
    (running : j.main.cancelled = false) (valid : PoolCounter.Valid j.pool)
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (h : RouteBound p (PoolCounter.installed p service level minimum slice worker caller o) v n) :
    ByTurn p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j n := by
  intro ks u added hit limit
  induction ks generalizing j xs v n added with
  | nil =>
    cases hit
    have eq : n = 0 := Nat.eq_zero_of_le_zero limit
    subst n
    cases h with
    | done src ready late => exact ⟨valid,_,_,_,_,_,_,3,src,running,v,live,late,.poll ready⟩
  | cons head ks ih =>
    obtain ⟨now,k⟩ := head
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨t,first,_,cost,last,rfl,rfl⟩ := hit
    have ev := event first
    have paid := (ev.paid (rules code entry) prior).1
    have active := (Drain.cancellation ev).trans running
    have next : PoolCounter.Valid t.pool := by
      obtain ⟨_,cell⟩ := valid
      exact ⟨_,countEvent ev PoolCounter.resuming cell⟩
    by_cases main : Signal.slot (route j now k) = 1
    · rcases h.advances live running prior.rows.cursor valid PoolCounter.resuming ev main with
        done | ⟨pos,w,found,after⟩
      · exact settled code entry wide paid (done.kept wide code entry prior first) last
      rw [routeSlot] at main
      simp only [List.map_cons,List.count_cons,main,beq_self_eq_true,if_true] at limit
      exact ih paid active next found after cost last (by omega)
    have same := background live prior.rows.cursor ev main
    rw [routeSlot] at main
    rw [List.map_cons,List.count_cons_of_ne main] at limit
    exact ih paid active next same h cost last limit

#print axioms settled
#print axioms RouteBound.byTurn
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
