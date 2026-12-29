import HostTaskClockBound
import HostTaskRoundBirth

/-! Both the initial launch and every later launch take the same
    five parent ticks. The reply changes only the auxiliary task slot.
    Establish this for every task id by inverting the real dispatcher. -/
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
variable {a : HostBox.Request emptyObs} {worker b : Raw.Budget} {o : Heap.Oracle}
    {act : Mutex.Act} {u child : Mutex.Start}

def Offered (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start) : Mutex.Act → Prop
  | .spawn tag c k => q.ctrl.live.fid = 10 ∧ tag = 14 ∧ Rounds.Born p q c ∧
      ∃ z, k = Mutex.Accept.back z ∧ z.ctrl.ticks = q.ctrl.ticks+5 ∧
        (Visits p root.budget q EchoShared.launch z ∨ Visits p b q EchoShared.launch z)
  | _ => True

theorem firstOffer (ok : Relay.Entry.Socket.offer p o q = some (u,child)) :
    Offered p b q (.spawn 14 child (Mutex.Accept.back u)) := by
  have born := Rounds.firstBorn ok
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨x,_,_,good,_,request,made,_,_,_,rfl,rfl⟩ := ok
  have fid : q.ctrl.live.fid = 10 := by
    apply Classical.byContradiction
    intro wrong
    simp [Relay.Entry.Socket.accepted,atLoop,wrong] at good
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,_,_,_,read,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := made
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at read
  obtain ⟨_,ran,_,ticks,_,_,rfl⟩ := read
  exact ⟨fid,rfl,born,_,rfl,ticks,.inl (visited ran).1⟩

theorem ordinaryOffer :
    Offered p b q (Relay.Entry.Socket.action p o worker q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split <;> trivial
    unfold Continuous.Rounds.action
    split
    · unfold Continuous.dispatch
      split <;> trivial
    · split <;> trivial
    · split <;> trivial
    · trivial
  split
  · trivial
  split
  · split <;> trivial
  unfold Mutex.Accept.dispatch
  split
  · exact firstOffer (by assumption)
  trivial

theorem retryOffer (ok : Again.attempt p b q = some act) : Offered p b q act := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨j,u,_,ok⟩ := ok
    cases j <;> obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok <;> cases eq <;> trivial
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  trivial

theorem cycleOffer : Offered p b q ((Cycle.driver p o b worker).dispatch q) := by
  cases extra : Cycle.extra p b q with
  | some op =>
    rw [Cycle.taken extra]
    cases Cycle.turn extra with
    | offer launched =>
      have fid : q.ctrl.live.fid = 10 := by
        apply Classical.byContradiction
        intro wrong
        have source := launched.start
        simp only [Cycle.atCopy,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at source
        obtain ⟨_,_,_,path,_⟩ := source
        simp [atLoop,wrong] at path
      exact ⟨fid,rfl,launched.child,_,rfl,launched.cost,.inr launched.seen⟩
    | finish | granted | denied | counted => trivial
  | none =>
    rw [Cycle.still extra]
    by_cases stop : Relay.Entry.Socket.action p o worker q = .fault .limit
    · cases run : Again.attempt p b q with
      | some op => rw [Again.exactStep run stop]; exact retryOffer run
      | none => rw [Again.retained run,stop];trivial
    rw [Again.same stop]
    exact ordinaryOffer

theorem tailOffer : Offered p a.budget q ((Rounds.workerTail p a worker).dispatch q) := by
  have chosen (kind : Tasks.Kind) : Offered p a.budget q (Mutex.choose p q kind) := by
    unfold Mutex.choose
    split <;> trivial
  simp only [Rounds.workerTail,Echo.choices,Growth.connected]
  split
  · exact chosen _
  split
  · exact chosen _
  split
  · trivial
  simp only [Rounds.service]
  split
  · split <;> trivial
  exact cycleOffer

#print axioms firstOffer
#print axioms ordinaryOffer
#print axioms retryOffer
#print axioms cycleOffer
#print axioms tailOffer
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
