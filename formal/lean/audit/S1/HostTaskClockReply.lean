import HostTaskClockFork

/-! Invert the actual conversion on receipt of the fresh task id.
    The optional is consumed, its temporary cleared, and the result
    handed to the still-pending detach code. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {x : Delivery} {u : Mutex.Start}

theorem firstReply (ok : Relay.Entry.Socket.convert p (Mutex.Accept.back q (some 2)) = some u) :
    Post.Trace p root.budget (some 2) (Post.before (some 2)) q.ctrl u.ctrl ∧
    u.data = q.data ∧ u.aux 35 = none ∧ u.aux 36 = none ∧
    u.aux 37 = some (.variant 4 0 [.task 2]) ∧
    u.aux 12 = q.aux 12 ∧ u.aux 17 = q.aux 17 := by
  simp only [Relay.Entry.Socket.convert,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  change Post.initialPart p (some 2) (Mutex.Accept.back q (some 2)) = some u at ok
  simp only [Post.initialPart,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,c,trace,t,frame,rfl⟩ := ok
  let after := setSlot (setSlot q.aux 35 (some (.optional (some (.task 2))))) 35 none
  change ((Switch.bindFields after [some 36] [.task 2]).bind fun slots =>
    (Makoto.S1.execute ⟨10,56⟩ slots (.bind 37 (.variant 4 0 [.move 36]))).toOption.bind
      fun dest => some ⟨dest,(Post.atLimit (some 2)).grants⟩) = some t at frame
  rw [Switch.bindFields] at frame
  split at frame <;> try contradiction
  change some (HostSpawn.Snapshot.mk (setSlot (setSlot (setSlot (setSlot
    (setSlot q.aux 35 (some (.optional (some (.task 2))))) 35 none)
    36 (some (.task 2))) 36 none) 37 (some (.variant 4 0 [.task 2])))
    (Post.atLimit (some 2)).grants) = some t at frame
  cases frame
  exact ⟨Post.traced trace,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Prepared.handles (h : Prepared bs p a s worker x) :
    x.parent.aux 35 = none ∧ x.parent.aux 36 = none ∧
    x.parent.aux 37 = some (.variant 4 0 [.task 2]) ∧
    x.parent.aux 12 = some (.shared (.mutex 1)) ∧
    x.parent.aux 17 = some (.shared (.atomic 2)) ∧
    x.parent.data = s.launch.data := by
  obtain ⟨_,data,one,two,three,left,right⟩ := firstReply h.reply
  have clock := (h.ready.admission (n := 57) (by decide)).accepted
    (by rw [h.ready.cost];exact Nat.le_refl 57) worker
  have carried : x.issued.data = s.launch.data ∧ x.issued.aux = s.launch.aux := by
    have source := h.issue
    simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at source
    obtain ⟨_,_,_,_,_,_,made,_,_,_,eq,_⟩ := source
    simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨_,_,_,_,_,read,_,_,_,_,_,_,_,_,_,_,_,_,eq',_⟩ := made
    rw [← eq,← eq']
    simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at read
    obtain ⟨_,ran,_,_,_,_,rfl⟩ := read
    exact (visited ran).2
  exact ⟨one,two,three,left.trans ((congrFun (carried.2.trans clock.2.2.1) 12).trans h.ready.held.1),
    right.trans ((congrFun (carried.2.trans clock.2.2.1) 17).trans h.ready.held.2),
    data.trans carried.1⟩

#print axioms firstReply
#print axioms Prepared.handles
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
