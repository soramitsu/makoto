import HostMixedShutdownNotify

/-! Read the scheduled atomic cell and decide with the actual count. A pending park carries no progress assumption. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
open Mutex.Accept
open Listener.Positive
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {fd x : Int}
    {cap total n i : Nat} {b : Raw.Budget} {s : Store} {v w a : Mutex.Start}

variable {z : Spans}

open Offset.Alone
open Listener.Configured (time)
variable {level minimum slice : Nat} {worker caller : Raw.Budget} {o : Heap.Oracle}
    {base : Mutex.Machine} {t : Mutex.Table}

structure Round (p : Schema.Program) (f : Func) (body : Raw.Block) (z : Spans)
    (v w : Mutex.Start) (fd : Int) (cap total : Nat) (x : Int)
    (m : Mutex.Machine) (t r : Mutex.Table) : Prop where
  read : ∃ s, Tasks.Step m (.running t) (.running s) ∧
    Tasks.Step m (.running s) (.running r)
  active : r.tasks.read 1 = some (.live 10 w)
  tasks : ∀ i, i ≠ 1 → r.tasks.read i = t.tasks.read i
  cells : ∀ i, r.cells.read i = t.cells.read i
  choice : Choice p f body z w fd cap total (decide (x ≥ (total : Int)))
  elapsed : w.ctrl.ticks = v.ctrl.ticks+3
  held : w.aux = v.aux

theorem Ready.round (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (live : t.tasks.read 1 = some (.live 10 v))
    (cell : t.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
    (range : 0 ≤ x ∧ x < 2^64) (add : base.wrap 3 = AtomicWords.add)
    (wide : 2 ≤ slice) (level minimum : Nat) (worker caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    ∃ w r, Round p f body z v w fd cap total x m t r := by
  intro m
  let b := time level minimum slice v
  have paid : v.ctrl.ticks < b.steps := by simp only [b,time,Listener.allowance]; omega
  have request := h.load src paid
  have issue := h.dispatch late request worker base caller o
  let s := EchoCounter.after t 1 10 2 3 .poll (Listener.Positive.save p b v) x
  let a := Listener.Positive.resume p b v x
  have fire : Tasks.Step m (.running t) (.running s) := by
    apply Tasks.Step.schedule live
    rw [show m.dispatch v = _ from issue]
    exact ((Listener.Positive.loaded request).firing (m := m) add cell _).mpr rfl
  obtain ⟨arrived,same,other,rest⟩ := Listener.Positive.returned p b v t x
  obtain ⟨loaded,tick,held⟩ := h.resume src paid range
  have spent : a.ctrl.ticks = v.ctrl.ticks+1 := tick
  have cost : a.ctrl.ticks+2 ≤ (time level minimum slice a).steps := by
    simp only [time,Listener.allowance]; omega
  obtain ⟨w,answer,choice,elapsed,rights⟩ := loaded.compare src cost
  have next : m.dispatch a = .next w :=
    loaded.dispatch (by omega) answer worker base caller o
  have test : Tasks.Step m (.running s) (.running (s.resume 1 10 w)) := by
    apply Tasks.Step.schedule (show s.tasks.read 1 = some (.live 10 a) from arrived)
    rw [next]
    exact .next
  refine ⟨w,s.resume 1 10 w,⟨s,fire,test⟩,?_,?_,?_,choice,elapsed.trans ?_,rights.trans held⟩
  · simp [Tasks.Pool.resume,Tasks.Table.put]
  · intro i ne
    change (Tasks.Table.put s.tasks 1 _).read i = _
    simp only [Tasks.Table.put,ne,ite_false]
    exact rest i ne
  · intro i
    by_cases eq : i = 2
    · subst i; exact same.trans cell.symm
    exact other i eq
  · rw [spent]

theorem Round.outcome {r : Mutex.Table}
    (h : Round p f body z v w fd cap total x
      (FirstPair.machineAt p level minimum slice worker base caller o) t r)
    (src : Layout p f body z) (wide : 4 ≤ slice) (late : 38 ≤ v.ctrl.ticks) :
    let b := time level minimum slice w
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    if x ≥ (total : Int) then
      Listener.Positive.finish p b w = some (.ret (number 0 .U8)) ∧
      Tasks.Step m (.running r) (.exit (number 0 .U8))
    else Pending p b f body z w fd cap total := by
  intro b m
  have paid : w.ctrl.ticks+4 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  have choice := h.choice
  split
  · rename_i enough
    rw [decide_eq_true enough] at choice
    have finish := choice.finish src paid
    have atEnd : m.dispatch w = .ret (number 0 .U8) :=
      choice.dispatch (by have := h.elapsed; omega) finish worker base caller o
    refine ⟨finish,Tasks.Step.schedule h.active ?_⟩
    rw [atEnd]
    exact (Listener.Positive.terminal finish m r _).mpr rfl
  · rename_i short
    rw [decide_eq_false short] at choice
    exact choice.pending src (by omega)

#print axioms Ready.round
#print axioms Round.outcome
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
