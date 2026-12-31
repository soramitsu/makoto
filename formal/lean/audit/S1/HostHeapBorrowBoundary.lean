import HostHeapBorrowRestore

/-! Recover the actual argument transfer and return from the
    machine effects. A suspended activation keeps its names and
    the completed call hands the names of its outputs back. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {obs : Machine.Obs}
    {w : Effects.World} {rs : Machine.Tape obs} {i : Nat} {code : Block}
    {dst : Option Nat} {args : List Arg} {ghosts : List Spec}
    {child up : Calls.Act} {rest : List Calls.Act} {arg : Option Schema.Operand}
    {s t : Store} {v : Full.Value} {change : Calls.Change}

theorem beginCall (ok : Valid m.live.store) (fn : p.fns[i]? = some g)
    (body : g.body = some code) (plain : g.intrinsic = none)
    (standing : Calls.Stands p f m.live)
    (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (start : Machine.perform p ⟨m,w,rs⟩ (.Call dst (.Fn i) args ghosts) =
      .ok {data := ⟨⟨child,m.input,up::m.saved,m.room-1⟩,w,rs⟩}) :
    up.fid = m.live.fid ∧ Valid up.store ∧ Valid child.store := by
  have notHost : Machine.marked p (.Call dst (.Fn i) args ghosts) = false := by
    simp [Machine.marked,fn,plain]
  simp only [Machine.perform,notHost,Bool.false_eq_true,if_false,
    Calls.performCall standing quiet] at start
  cases ran : Calls.reach p m dst i args ghosts with
  | error e => rw [ran] at start;contradiction
  | ok d =>
    rw [ran] at start
    simp only [Calls.reach,fn,must,Bind.bind,Except.bind,Calls.opOf,body,Calls.output,Calls.readTarget,
      Option.isSome_some,Bool.true_or,if_true,Bool.false_eq_true,if_false] at ran
    simp only [Calls.call,bindOk,reqOk,mustOk,pureOk,Prod.exists] at ran
    obtain ⟨_,_,_,_,_,_,_,_,give,_,_,_,_,eq⟩ := ran
    obtain ⟨passed,parent⟩ := lent ok give
    cases eq
    cases start
    refine ⟨rfl,parent,?_⟩
    simp only [Valid,Store.every,List.all_append,passed,Bool.true_and,List.all_eq_true]
    intro x mem
    rw [List.eq_of_mem_replicate mem]
    simp [Full.empty,Full.Value.every,label]

theorem answered (saved : m.saved = up::rest) (parent : Valid up.store)
    (ok : Valid s) (out : v.every label = true) (hit : Calls.answer p m s v = .ok change) :
    Valid change.data.live.store := by
  simp only [Calls.answer,saved,bindOk,mustOk,reqOk,pureOk,Prod.exists] at hit
  obtain ⟨_,_,_,_,get,_,_,_,give,rfl⟩ := hit
  have names := resumed parent (collected ok get) out give
  exact names

theorem returned (saved : m.saved = up::rest) (parent : Valid up.store)
    (ok : Valid m.live.store) (hit : Calls.perform p m (.Return arg) = .ok change) :
    Valid change.data.live.store := by
  cases arg with
  | none =>
    simp only [Calls.perform,bindOk,mustOk,reqOk,pureOk,Prod.exists,Prod.mk.injEq] at hit
    obtain ⟨_,_,_,_,_,_,⟨rfl,rfl⟩,answer⟩ := hit
    exact answered saved parent ok (by simp [Full.unit,Full.Value.every,label]) answer
  | some x =>
    simp only [Calls.perform,bindOk,mustOk,reqOk,Prod.exists] at hit
    obtain ⟨_,_,_,_,_,_,get,answer⟩ := hit
    obtain ⟨out,names⟩ := Storage.operand ok get
    exact answered saved parent names out answer

theorem finishCall (saved : m.saved = up::rest) (parent : Valid up.store)
    (ok : Valid m.live.store) (hit : Machine.perform p ⟨m,w,rs⟩ (.Return arg) =
      .ok {data := ⟨⟨{up with store := t},m.input,rest,m.room+1⟩,w,rs⟩}) :
    Valid t := by
  simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false] at hit
  cases ran : Calls.perform p m (.Return arg) with
  | error e => rw [ran] at hit; contradiction
  | ok d =>
    have valid := returned saved parent ok ran
    rw [ran] at hit
    rcases d with ⟨⟨⟨_,_,_,_,_⟩,_,_,_⟩,_,_⟩
    cases hit
    exact valid

#print axioms beginCall
#print axioms answered
#print axioms returned
#print axioms finishCall
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
