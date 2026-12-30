import HostMixedCapacitySite

/-! Describe the configured listener with its real clock. A
    positive limit consumes its own seven-tick turn. The zero
    path starts directly with discovery on the original frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

structure Entry (p : Schema.Program) (level : Nat) (a u : Mutex.Start) (cap : Nat) : Prop where
  test : Target a
  header : Target u
  next : openAt p level u = none
  time : u.ctrl.ticks = a.ctrl.ticks + (if cap = 0 then 6 else 7)
  first : openAt p level a =
    if 38 ≤ a.ctrl.ticks ∧ cap ≠ 0 then some u else none

theorem enterAt (h : Context p req r x q addr cap) (ok : ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j) (level : Nat) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    ∃ l, Raw.Retry.listener (code r x q) = some l ∧
      let u := headerAt a (code r x q) l a.ctrl.ticks cap
      EchoParent.Poll (store u) (descriptor x addr) cap (waiter cap) 0 ∧
      Listener.Positive.Kept a u ∧ Entry p level a u cap := by
  intro a
  obtain ⟨z,source⟩ := layout h (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨base,live,_⟩ := start h source listener filled mk
  obtain ⟨l,loop,poll,kept,hit⟩ := reached h ok listener filled mk level
  have init := atDecision base live source (n := a.ctrl.ticks) rfl
  obtain ⟨top,miss⟩ := atHeader (level := level) (n := a.ctrl.ticks) base live source loop
  refine ⟨l,loop,poll,kept,init,top,miss,?_,?_⟩
  · change a.ctrl.ticks + cost cap + 3 = _
    unfold cost
    split <;> rfl
  by_cases off : cap = 0
  · subst cap
    rw [if_neg (fun b => b.2 rfl)]
    exact noWaiter live
  rw [if_neg off] at hit
  have id : a.ctrl.live.fid = 10 := rfl
  have idle : Constructor.current a = none := init.current
  split
  next late =>
    simp [openAt,idle,id,late.1,guard]
    exact hit.1
  next early =>
    have small : ¬38 ≤ a.ctrl.ticks := fun x => early ⟨x,off⟩
    simp [openAt,small,guard]
    <;> rfl

def reading (p : Schema.Program) (level minimum slice : Nat) (m : Mutex.Machine)
    (a : Mutex.Start) : Mutex.Act :=
  if a.ctrl.ticks < 38 then m.dispatch a else
    match Listener.Configured.receive p (Listener.Configured.time level minimum slice a) a with
    | some (_,v,_) => .next v
    | none => m.dispatch a

theorem readTurn (target : Target a) (miss : openAt p level a = none) :
    (machine p b o (install p level minimum slice worker m)).dispatch a =
      reading p level minimum slice m a := by
  rw [Listener.transparent target.current,Listener.Configured.ordinary miss]
  have skip : send p (Listener.Configured.time level minimum slice a) worker a = none := by
    cases hit : send p (Listener.Configured.time level minimum slice a) worker a with
    | none => rfl
    | some pair =>
      obtain ⟨v,c⟩ := pair
      have copy := (Listener.Configured.sent hit).copy
      rw [target.ordinary] at copy
      contradiction
  simp only [Listener.Configured.service,skip,reading]
  cases Listener.Configured.receive p (Listener.Configured.time level minimum slice a) a <;> rfl

theorem Entry.dispatch (seen : Entry p level a u cap) :
    (machine p b o (install p level minimum slice worker m)).dispatch a =
      if 38 ≤ a.ctrl.ticks ∧ cap ≠ 0 then
        if a.ctrl.ticks + 7 ≤ Listener.allowance minimum slice a then .next u else .fault .limit
      else reading p level minimum slice m a := by
  have first := seen.first
  split
  next start =>
    rw [if_pos start] at first
    exact Listener.Configured.dispatch first
  next stop =>
    rw [if_neg stop] at first
    exact readTurn seen.test first

#print axioms enterAt
#print axioms readTurn
#print axioms Entry.dispatch
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
