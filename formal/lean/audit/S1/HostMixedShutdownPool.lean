import HostMixedShutdownDuties
import HostMixedPollingPoolDuties

/-! The installed driver preserves the full U64 counter through every worker prefix. Only a short delayed read needs a pending continuation proof. -/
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

theorem PoolCounter.Valid.typedReads (initial : PoolCounter.Valid t)
    (law : PoolCounter.Law m) : Shutdown.TypedReads m t := by
  intro s path
  obtain ⟨x,cell,typed⟩ := (initial.delay law path).cell
  exact ⟨x,cell,of_decide_eq_true typed⟩

namespace Shutdown
variable {z : Spans}

theorem Ready.pool (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : t.tasks.read 1 = some (.live 10 v))
    (bound : 1 < t.tasks.next) (wide : 4 ≤ slice) (initial : PoolCounter.Valid t)
    (service : HostBox.Request emptyObs) (level minimum : Nat)
    (worker caller : Raw.Budget) (o : Heap.Oracle) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    Offset.Alone.Safe m (.running t) ↔ Delay.Clean m t ∧
      Waits p f body z fd cap total level minimum slice m t v := by
  have law : PoolCounter.Law (PoolCounter.installed p service level minimum slice worker caller o) :=
    PoolCounter.resuming
  exact h.typed src late live bound wide (initial.typedReads law)

/-- Expose the recorded counter and the preserved registry invariant
    for both the comparison and any subsequent local wake resumption. -/
theorem Waits.delayed (wait : Waits p f body z fd cap total level minimum slice m t v)
    (initial : PoolCounter.Valid t) (law : PoolCounter.Law m)
    (path : Delay m t (.running s)) :
    PoolCounter.Valid s ∧ ∃ x, CounterAt s x ∧
      (x < (total : Int) →
        ∃ w, Round p f body z v w fd cap total x m s (s.resume 1 10 w) ∧
          Pending p (time level minimum slice w) f body z w fd cap total ∧
          Offset.Alone.Safe m (.running (s.resume 1 10 w)) ∧
          PoolCounter.Valid (s.resume 1 10 w) ∧
          ∀ u : Mutex.Start, PoolCounter.Valid ((s.resume 1 10 w).resume 1 10 u)) := by
  have valid := initial.delay law path
  obtain ⟨x,cell,typed⟩ := valid.cell
  refine ⟨valid,x,⟨cell,typed⟩,?_⟩
  intro short
  have range : 0 ≤ x ∧ x < 2^64 := of_decide_eq_true typed
  obtain ⟨w,_,round,pending,safe⟩ := wait s path x cell range.1 short
  exact ⟨w,round,pending,safe,valid.same rfl,fun _ => valid.same rfl⟩

theorem Ready.enough (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : t.tasks.read 1 = some (.live 10 v))
    (bound : 1 < t.tasks.next) (wide : 4 ≤ slice) (initial : PoolCounter.Valid t)
    {service : HostBox.Request emptyObs}
    (enough : ∀ s, Delay (PoolCounter.installed p service level minimum slice worker caller o)
      t (.running s) → ∀ x, CounterAt s x → x ≥ (total : Int)) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    Offset.Alone.Safe m (.running t) ↔ Delay.Clean m t := by
  refine Iff.trans (h.pool src late live bound wide initial service level minimum worker caller o) ?_
  refine ⟨And.left,fun clean => ⟨clean,?_⟩⟩
  intro s path x cell nonneg short
  have range : 0 ≤ x ∧ x < 2^64 := by have := h.bounds; omega
  have complete := enough s path x ⟨cell,decide_eq_true range⟩
  omega

#print axioms PoolCounter.Valid.typedReads
#print axioms Ready.pool
#print axioms Waits.delayed
#print axioms Ready.enough
end Shutdown
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
