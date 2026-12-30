import HostMixedShutdownRound
import HostMixedSoloMoves

/-! With only the parent runnable, a completed counter determines
    all three remaining scheduler steps. Every prefix has either
    a unique continuation or the successful zero return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
open Offset.Alone
open Listener.Configured (time)
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {v w : Mutex.Start} {z : Spans}
    {m base : Mutex.Machine} {t : Mutex.Table} {out : Mutex.Accept.Choices.State}

structure Forced (m : Mutex.Machine) (t : Mutex.Table) (v : Mutex.Start)
    (out : Mutex.Accept.Choices.State) : Prop where
  only : Only t v
  fire : ∀ y, Tasks.Fire m t 1 10 (m.dispatch v) y ↔ y = out

theorem Forced.step (h : Forced m t v out) (y : Mutex.Accept.Choices.State) :
    Tasks.Step m (.running t) y ↔ y = out :=
  h.only.schedule.trans (h.fire y)

theorem Forced.safe (h : Forced m t v out) : Offset.Alone.Safe m (.running t) ↔ Offset.Alone.Safe m out :=
  h.only.enabled.trans (Offset.Alone.single ((h.fire out).mpr rfl) (fun y => (h.fire y).mp))

theorem Ready.forced (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (only : Only t v)
    (cell : t.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
    (range : 0 ≤ x ∧ x < 2^64) (met : x ≥ (total : Int))
    (add : base.wrap 3 = AtomicWords.add) (wide : 4 ≤ slice)
    (level minimum : Nat) (worker caller : Raw.Budget) (o : Heap.Oracle) :
    let m := FirstPair.machineAt p level minimum slice worker base caller o
    ∃ a s w r, Forced m t v (.running s) ∧ Forced m s a (.running r) ∧
      Forced m r w (.exit (number 0 .U8)) := by
  intro m
  let b := time level minimum slice v
  have paid : v.ctrl.ticks < b.steps := by simp only [b,time,Listener.allowance]; omega
  have request := h.load src paid
  let a := Listener.Positive.resume p b v x
  let s := EchoCounter.after t 1 10 2 3 .poll (Listener.Positive.save p b v) x
  have first : Forced m t v (.running s) := by
    refine ⟨only,fun y => ?_⟩
    have issue := h.dispatch late request worker base caller o
    rw [show m.dispatch v = _ from issue]
    exact (Listener.Positive.loaded request).firing (m := m) add cell y
  obtain ⟨arrived,_,_,rest⟩ := Listener.Positive.returned p b v t x
  have one : Only s a := ⟨arrived,fun j ne => (rest j ne).trans (only.2 j ne)⟩
  obtain ⟨loaded,tick,_⟩ := h.resume src paid range
  have spent : a.ctrl.ticks = v.ctrl.ticks+1 := tick
  have cost : a.ctrl.ticks+2 ≤ (time level minimum slice a).steps := by
    simp only [time,Listener.allowance]; omega
  obtain ⟨w,answer,choice,elapsed,_⟩ := loaded.compare src cost
  have next : m.dispatch a = .next w :=
    loaded.dispatch (by omega) answer worker base caller o
  let r := s.resume 1 10 w
  have test : Forced m s a (.running r) := by
    refine ⟨one,fun y => ?_⟩
    rw [next]
    constructor
    · intro ran; cases ran; rfl
    · rintro rfl; exact .next
  rw [decide_eq_true met] at choice
  have enough : w.ctrl.ticks+4 ≤ (time level minimum slice w).steps := by
    simp only [time,Listener.allowance]; omega
  have finish := choice.finish src enough
  have endAt : m.dispatch w = .ret (number 0 .U8) :=
    choice.dispatch (by omega) finish worker base caller o
  refine ⟨a,s,w,r,first,test,one.resume w,fun y => ?_⟩
  rw [endAt]
  exact Listener.Positive.terminal finish m r y

theorem Ready.solo (h : Ready p f body z v fd cap total) (src : Layout p f body z)
    (late : 38 ≤ v.ctrl.ticks) (only : Only t v)
    (cell : t.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
    (range : 0 ≤ x ∧ x < 2^64) (met : x ≥ (total : Int))
    (add : base.wrap 3 = AtomicWords.add) (wide : 4 ≤ slice)
    (level minimum : Nat) (worker caller : Raw.Budget) (o : Heap.Oracle) :
    Offset.Alone.Safe (FirstPair.machineAt p level minimum slice worker base caller o) (.running t) := by
  obtain ⟨_,_,_,_,first,test,exit⟩ :=
    h.forced src late only cell range met add wide level minimum worker caller o
  exact first.safe.mpr (test.safe.mpr (exit.safe.mpr exitSafe))

#print axioms Forced.step
#print axioms Forced.safe
#print axioms Ready.forced
#print axioms Ready.solo
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
