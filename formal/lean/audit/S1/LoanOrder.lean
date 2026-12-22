import LoanTraceSound

/-! A completed call in a checked history carries its exact initialized
entry. Replay that invocation at any permitted order, preserving every
nested frame and the whole record, including the held caller slots. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

variable {p : Schema.Program} {s : Frame} {r : Record} {a b : Structured.Choice}

def Entered (r : Record) := ∃ x y u v, r.entry = Example.outerInput x y u v

theorem typed (h : ∃ t, Restored t r) : Entered r := by
  obtain ⟨t,ok⟩ := h
  cases ok with
  | @direct x y u v _ valid _ _ _ _ | @step x y u v _ _ _ _ _ valid _ _ _ _ =>
    exact ⟨x,y,u,v,valid.input⟩

theorem dispatch_order (entered : Entered r)
    (ran : fire (Sequence.Demo.series 1) a.val dispatch s = some r) (b : Structured.Choice) :
    fire (Sequence.Demo.series 1) b.val dispatch s = some r := by
  cases sent : send s dispatch with
  | none => simp [fire,sent] at ran
  | some pair =>
    obtain ⟨held,input⟩ := pair
    simp only [fire,sent,bind,Option.bind_some] at ran ⊢
    obtain ⟨⟨out,events⟩,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨answer,done,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    obtain ⟨x,y,u,v,eq⟩ := entered
    change input = Example.outerInput x y u v at eq
    subst input
    obtain ⟨reply,es,_,_,_,_,all⟩ := Inner.dispatch x y u v
    change Inner.simulate (atIndex 1) a.val 4 8 (Example.outerInput x y u v) = _ at first
    cases Option.some.inj (first.symm.trans (all _ a.property))
    refine Option.bind_eq_some_iff.mpr ⟨_,all _ b.property,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨answer,done,rfl⟩

theorem exit_order (link : Structured.Interface p) (entered : Entered r)
    (ran : exitCall p a.val s = some r) (b : Structured.Choice) :
    exitCall p b.val s = some r := by
  simp only [exitCall,link.1,link.2,bind,Option.bind_some] at ran ⊢
  exact dispatch_order (a := a) entered ran b

theorem step_order (link : Structured.Interface p) (entered : Entered r)
    (ran : stepCall p a.val s = some r) (b : Structured.Choice) :
    stepCall p b.val s = some r := by
  simp only [stepCall,link.1,link.2,bind,Option.bind_some] at ran ⊢
  obtain ⟨⟨root,entry⟩,sent,called⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨record,invoke,sub⟩ := Option.bind_eq_some_iff.mp called
  obtain ⟨value,subtracted,finish⟩ := Option.bind_eq_some_iff.mp sub
  obtain ⟨t,resumed,eq⟩ := Option.bind_eq_some_iff.mp finish
  cases eq
  have again := dispatch_order (a := a) (r := record) entered invoke b
  refine Option.bind_eq_some_iff.mpr ⟨_,sent,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,again,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,subtracted,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,resumed,rfl⟩

variable {before after : State} {k : Loop.Op} {ops : List Loop.Op}

theorem operation (link : Structured.Interface p) (safe : Safe after.history)
    (ok : perform p a.val before k = some after) (b : Structured.Choice) :
    perform p b.val before k = some after := by
  cases k with
  | copy | zero16 | positive | increment => exact ok
  | dispatch =>
    simp only [perform,Option.map_eq_some_iff] at ok ⊢
    obtain ⟨r,ran,rfl⟩ := ok
    exact ⟨r,exit_order (a := a) link (typed (safe r List.mem_cons_self)) ran b,rfl⟩
  | step =>
    simp only [perform,Option.map_eq_some_iff] at ok ⊢
    obtain ⟨r,ran,rfl⟩ := ok
    exact ⟨r,step_order (a := a) link (typed (safe r List.mem_cons_self)) ran b,rfl⟩

theorem straight (link : Structured.Interface p) (safe : Safe after.history)
    (ok : block p a.val ops before = some after) (b : Structured.Choice) :
    block p b.val ops before = some after := by
  induction ops generalizing before with
  | nil => exact ok
  | cons head rest ih =>
    obtain ⟨u,first,tail⟩ := Option.bind_eq_some_iff.mp ok
    have ran : block p a.val rest u = some after := tail
    have good := earlier (after_block ran) safe
    exact Option.bind_eq_some_iff.mpr ⟨u,operation (a := a) link good first b,ih ran⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
