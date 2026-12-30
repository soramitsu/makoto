import HostMixedShutdownSnapshot

/-! Reduce all schedules before the parent reads, without assigning a stale value to the atomic cell or assuming that the parent must run. -/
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

namespace Shutdown
variable {z : Spans}

/-- For states not yet certified to retain a typed atomic cell, require
    progress and account explicitly for any untyped value the load can take. -/
def CellDuties (p : Schema.Program) (b : Raw.Budget) (m : Mutex.Machine)
    (t : Mutex.Table) (v : Mutex.Start) :=
  ∀ s, Delay m t (.running s) → Delay.Pollable m s ∧
    ∀ value, s.cells.read 2 = some ⟨.atomic,3,value⟩ → ¬AtomicWords.typed .U64 value →
      Offset.Alone.Safe m (.running (s.resume 1 10 (Listener.Positive.save p b v 46 value)))

def Waits (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Spans)
    (fd : Int) (cap total level minimum slice : Nat) (m : Mutex.Machine)
    (t : Mutex.Table) (v : Mutex.Start) :=
  ∀ s, Delay m t (.running s) → ∀ x, s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩ →
    0 ≤ x → x < (total : Int) → WaitDuty p f body z fd cap total level minimum slice m s v x

theorem Ready.delayed (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : t.tasks.read 1 = some (.live 10 v))
    (bound : 1 < t.tasks.next) (wide : 4 ≤ slice)
    (level minimum : Nat) (worker : Raw.Budget) (base : Mutex.Machine)
    (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    Offset.Alone.Safe m (.running t) ↔ Delay.Clean m t ∧
      CellDuties p (time level minimum slice v) m t v ∧
      Waits p f body z fd cap total level minimum slice m t v := by
  intro m
  let b := time level minimum slice v
  have paid : v.ctrl.ticks < b.steps := by simp only [b,time,Listener.allowance]; omega
  have issue : m.dispatch v = .atomic 2 3 (.load (Listener.Positive.save p b v 46)) :=
    h.dispatch late (h.load src paid) worker base caller o
  rw [Delay.safeLoad live bound issue]
  constructor
  · rintro ⟨clean,go⟩
    refine ⟨clean,fun s path => ⟨(go s path).1,fun value slot _ => (go s path).2 value slot⟩,?_⟩
    intro s path x cell nonneg short
    obtain ⟨here,fresh⟩ := path.live live bound
    have range : 0 ≤ x ∧ x < 2^64 := by have := h.bounds; omega
    exact (h.afterLoad src late here fresh (clean.after path) cell range wide).mp
      ((go s path).2 _ cell) short
  rintro ⟨clean,ordinary,wait⟩
  refine ⟨clean,?_⟩
  intro s path
  refine ⟨(ordinary s path).1,?_⟩
  intro value slot
  by_cases typed : AtomicWords.typed .U64 value
  · obtain ⟨x,rfl,fit⟩ := typed
    have range : 0 ≤ x ∧ x < 2^64 := of_decide_eq_true fit
    obtain ⟨here,fresh⟩ := path.live live bound
    exact (h.afterLoad (x := x) src late here fresh (clean.after path) slot range wide).mpr
      (wait s path x slot range.1)
  exact (ordinary s path).2 value slot typed

def TypedReads (m : Mutex.Machine) (t : Mutex.Table) :=
  ∀ s, Delay m t (.running s) → ∃ x, s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩ ∧
    0 ≤ x ∧ x < 2^64

theorem TypedReads.discharged (reads : TypedReads m t)
    (p : Schema.Program) (b : Raw.Budget) (v : Mutex.Start) :
    CellDuties p b m t v := by
  intro s path
  obtain ⟨x,cell,range⟩ := reads s path
  refine ⟨.inl ⟨_,cell⟩,?_⟩
  intro value slot untyped
  rw [cell] at slot
  cases slot
  exact False.elim (untyped ⟨x,rfl,decide_eq_true range⟩)

theorem Ready.typed (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : t.tasks.read 1 = some (.live 10 v))
    (bound : 1 < t.tasks.next) (wide : 4 ≤ slice)
    (reads : TypedReads (FirstPair.machineAt p level minimum slice worker base caller o) t) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    Offset.Alone.Safe m (.running t) ↔ Delay.Clean m t ∧
      Waits p f body z fd cap total level minimum slice m t v := by
  refine Iff.trans (h.delayed src late live bound wide level minimum worker base caller o) ?_
  exact and_congr_right fun _ => ⟨And.right,fun wait => ⟨reads.discharged _ _ _,wait⟩⟩

#print axioms Ready.delayed
#print axioms TypedReads.discharged
#print axioms Ready.typed
end Shutdown
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
