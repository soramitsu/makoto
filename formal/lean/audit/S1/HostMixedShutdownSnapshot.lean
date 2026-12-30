import HostMixedShutdownRead

/-! A selected load is read-only. Its local comparison can run first, even if another worker changes the cell before the actual comparison. -/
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

/-- A short read leaves a concrete parked branch. The safety obligation
    is for its actual task table, including every remaining worker. -/
def WaitDuty (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Spans)
    (fd : Int) (cap total level minimum slice : Nat) (m : Mutex.Machine)
    (s : Mutex.Table) (v : Mutex.Start) (x : Int) : Prop :=
  let a := Listener.Positive.resume p (time level minimum slice v) v x
  ∃ w, m.dispatch a = .next w ∧
    Round p f body z v w fd cap total x m s (s.resume 1 10 w) ∧
    Pending p (time level minimum slice w) f body z w fd cap total ∧
    Offset.Alone.Safe m (.running (s.resume 1 10 w))

theorem Ready.snapshot (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : s.tasks.read 1 = some (.live 10 v))
    (cell : s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
    (range : 0 ≤ x ∧ x < 2^64) (wide : 2 ≤ slice)
    (level minimum : Nat) (worker : Raw.Budget) (base : Mutex.Machine)
    (caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    let a := Listener.Positive.resume p (time level minimum slice v) v x
    ∃ w, m.dispatch a = .next w ∧ Round p f body z v w fd cap total x m s (s.resume 1 10 w) := by
  intro m a
  let b := time level minimum slice v
  have paid : v.ctrl.ticks < b.steps := by simp only [b,time,Listener.allowance]; omega
  have request := h.load src paid
  have issue := h.dispatch late request worker base caller o
  have fire : Tasks.Step m (.running s) (.running (s.resume 1 10 a)) := by
    apply Tasks.Step.schedule live
    rw [show m.dispatch v = _ from issue]
    exact Delay.poll m cell (Listener.Positive.save p b v 46)
  obtain ⟨loaded,tick,held⟩ := h.resume src paid range
  have spent : a.ctrl.ticks = v.ctrl.ticks+1 := tick
  have cost : a.ctrl.ticks+2 ≤ (time level minimum slice a).steps := by
    simp only [time,Listener.allowance]; omega
  obtain ⟨w,answer,choice,elapsed,rights⟩ := loaded.compare src cost
  have next : m.dispatch a = .next w :=
    loaded.dispatch (by omega) answer worker base caller o
  have test : Tasks.Step m (.running (s.resume 1 10 a)) (.running (s.resume 1 10 w)) := by
    have arrived : (s.resume 1 10 a).tasks.read 1 = some (.live 10 a) := by
      simp [Tasks.Pool.resume,Tasks.Table.put]
    apply Tasks.Step.schedule arrived
    rw [next,← Delay.resumeTwice s a w]
    exact .next
  refine ⟨w,next,⟨s.resume 1 10 a,fire,test⟩,?_,?_,fun _ => rfl,choice,
    elapsed.trans ?_,rights.trans held⟩
  · simp [Tasks.Pool.resume,Tasks.Table.put]
  · intro i ne
    simp [Tasks.Pool.resume,Tasks.Table.put,ne]
  · rw [spent]

theorem Round.safeExit (round : Round p f body z v w fd cap total x
      (FirstPair.machineAt p level minimum slice worker base caller o) s (s.resume 1 10 w))
    (src : Layout p f body z) (late : 38 ≤ v.ctrl.ticks)
    (live : s.tasks.read 1 = some (.live 10 v)) (bound : 1 < s.tasks.next)
    (clean : Delay.Clean (FirstPair.machineAt p level minimum slice worker base caller o) s)
    (wide : 4 ≤ slice) (enough : x ≥ (total : Int)) :
    Offset.Alone.Safe (FirstPair.machineAt p level minimum slice worker base caller o)
      (.running (s.resume 1 10 w)) := by
  have choice := round.choice
  rw [decide_eq_true enough] at choice
  have paid : w.ctrl.ticks+4 ≤ (time level minimum slice w).steps := by
    simp only [time,Listener.allowance]; omega
  have turn := choice.dispatch (by have := round.elapsed; omega) (choice.finish src paid)
    worker base caller o
  exact (Delay.returning round.active bound turn).mpr (clean.resume live bound w)

theorem Ready.afterLoad (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : s.tasks.read 1 = some (.live 10 v))
    (bound : 1 < s.tasks.next)
    (clean : Delay.Clean (FirstPair.machineAt p level minimum slice worker base caller o) s)
    (cell : s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
    (range : 0 ≤ x ∧ x < 2^64) (wide : 4 ≤ slice) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    let a := Listener.Positive.resume p (time level minimum slice v) v x
    Offset.Alone.Safe m (.running (s.resume 1 10 a)) ↔
      (x < (total : Int) → WaitDuty p f body z fd cap total level minimum slice m s v x) := by
  intro m a
  have arrived : (s.resume 1 10 a).tasks.read 1 = some (.live 10 a) := by
    simp [Tasks.Pool.resume,Tasks.Table.put]
  have reduced {w} (next : m.dispatch a = .next w) :
      Offset.Alone.Safe m (.running (s.resume 1 10 a)) ↔
      Offset.Alone.Safe m (.running (s.resume 1 10 w)) := by
    rw [FirstPair.consume arrived bound next,Delay.resumeTwice]
  obtain ⟨w,next,round⟩ := h.snapshot src late live cell range (by omega : 2 ≤ slice)
    level minimum worker base caller o
  constructor
  · intro safe short
    have decision := round.outcome src wide late
    rw [if_neg (by omega : ¬x ≥ (total : Int))] at decision
    exact ⟨w,next,round,decision,(reduced next).mp safe⟩
  intro wait
  by_cases enough : x ≥ (total : Int)
  · exact (reduced next).mpr (round.safeExit src late live bound clean wide enough)
  obtain ⟨u,test,_,_,rest⟩ := wait (by omega)
  exact (reduced test).mpr rest

#print axioms Ready.snapshot
#print axioms Round.safeExit
#print axioms Ready.afterLoad
end Shutdown
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
