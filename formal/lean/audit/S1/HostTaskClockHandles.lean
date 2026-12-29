import HostTaskClockReply

/-! Recover the actual worker argument order and both handle moves.
    No handle or detached worker frame is supplied by the caller. -/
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
    {x : Delivery} {u z : Mutex.Start} {args : List Arg}
    {source sent left : Makoto.S1.Frame}

theorem movedArgs (read : Child.snapshot q = some source)
    (first : q.aux 1 = some (.shared (.mutex 1))) (second : q.aux 2 = some (.shared (.atomic 2)))
    (layout : args.mapM Closure.decode = some (Closure.plan EchoClosure.types))
    (moved : Closure.relay source args = some (sent,left)) :
    sent 1 = some (.shared (.mutex 1)) ∧ sent 2 = some (.shared (.atomic 2)) ∧
    left 1 = none ∧ left 2 = none := by
  unfold Child.snapshot at read
  split at read <;> try contradiction
  simp only [first,second,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at read
  obtain ⟨_,_,_,_,rfl⟩ := read
  rw [Closure.relay,layout] at moved
  cases moved
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem enteredHandles (shape : workerCall q = true)
    (first : q.aux 1 = some (.shared (.mutex 1))) (second : q.aux 2 = some (.shared (.atomic 2)))
    (ran : Child.enter p worker q = some u) :
    u.aux 1 = some (.shared (.mutex 1)) ∧ u.aux 2 = some (.shared (.atomic 2)) := by
  unfold Child.enter at ran
  split at ran <;> try contradiction
  rename_i window ctrl
  simp only [workerCall,ctrl] at shape
  split at shape <;> try contradiction
  rename_i args x y stack
  have found := of_decide_eq_true shape
  have win := Raw.Cont.block.inj (List.cons.inj stack).1
  subst window
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
  obtain ⟨⟨stmt,next⟩,fetch,ran⟩ := ran
  change some _ = some (stmt,next) at fetch
  cases fetch
  simp only at ran
  split at ran <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists] at ran
  obtain ⟨_,_,source,read,sent,left,pass,ran⟩ := ran
  have holds := movedArgs read first second found pass
  split at ran <;> try contradiction
  simp only [holds.1,holds.2.1] at ran
  split at ran <;> try contradiction
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran <;> try contradiction
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  exact ⟨rfl,rfl⟩

theorem Prepared.workerHeld (h : Prepared bs p a s worker x) :
    x.service.aux 1 = some (.shared (.mutex 1)) ∧ x.service.aux 2 = some (.shared (.atomic 2)) := by
  obtain ⟨⟨w,first⟩,run⟩ := Rounds.provisioned h.branch
  obtain ⟨_,_,mu,atom,_⟩ := h.born
  simp only [Relay.Entry.Socket.enter,mu,atom] at first
  split at first <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at first
  obtain ⟨_,⟨⟨⟨⟨⟨⟨⟨shape,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := first
  exact enteredHandles (q := Continuous.beginWorker worker x.child x.child.data.host.tape)
    shape mu atom run

#print axioms movedArgs
#print axioms enteredHandles
#print axioms Prepared.workerHeld
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
