import HostTaskClockDelivery

/-! The parent spends five ticks before publishing worker 2 and two
    more to convert its reply. Check the transition and its refusal
    at every allowance, including the last underpaid tick. -/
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
    {n : Nat} {x : Delivery}

theorem Prepared.offerAt (h : Prepared bs p a s worker x) (n : Nat) :
    (checkedMachine p (recap a n) worker).dispatch s.launch =
      if 62 ≤ n then .spawn 14 x.child (Mutex.Accept.back x.issued) else .fault .limit := by
  have low : s.launch.ctrl.ticks < root.budget.steps := by rw [h.ready.cost];decide
  have away : s.launch.ctrl.ticks ≠ 38 := by rw [h.ready.cost];decide
  have left : s.launch.aux 1 = none := by
    have ok := h.atOffer
    simp only [socketSite,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
    exact ok.1.1.1.1.2
  have openAt : spent Raw.machine root.budget s.launch.ctrl = false := by
    unfold spent;split <;> simp [low]
  have chosen : Relay.Entry.Socket.action p a.oracle worker s.launch =
      .spawn 14 x.child (Mutex.Accept.back x.issued) := by
    simp [Relay.Entry.Socket.action,left,openAt,h.ready.cost,Mutex.Accept.dispatch,h.issue]
  have step := socket (a := recap a n) h.atOffer low away h.ready.depth chosen (by simp)
  rw [step,ordinary]
  have cost : (Mutex.Accept.back x.issued none).ctrl.ticks = 62 := h.cost
  rw [cost]
  split
  · exact covered (by rw [h.ready.cost];decide) (by assumption)
  exact falls (show 62 > n by omega)

theorem Prepared.convertAt (h : Prepared bs p a s worker x) (n : Nat) :
    (checkedMachine p (recap a n) worker).dispatch x.reply =
      if 64 ≤ n then .next x.parent else .fault .limit := by
  have low : x.reply.ctrl.ticks < root.budget.steps := by rw [h.cost];decide
  have away : x.reply.ctrl.ticks ≠ 38 := by rw [h.cost];decide
  have left : x.reply.aux 1 = none := by
    have ok := h.atReply
    simp only [socketSite,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
    exact ok.1.1.1.1.2
  have openAt : spent Raw.machine root.budget x.reply.ctrl = false := by
    unfold spent;split <;> simp [low]
  have chosen : Relay.Entry.Socket.action p a.oracle worker x.reply = .next x.parent := by
    simp [Relay.Entry.Socket.action,left,openAt,h.cost,h.reply]
  have step := socket (a := recap a n) h.atReply low away h.ready.depth chosen (by simp)
  rw [step,ordinary,h.returned.1]
  split
  · exact covered (by rw [h.cost];decide) (by assumption)
  exact falls (show 64 > n by omega)

theorem Prepared.parentPassage (h : Prepared bs p a s worker x) (paid : 64 ≤ n) :
    Passage p (recap a n).budget x.reply.ctrl x.parent.ctrl := by
  exact convertReplies ⟨paid,Nat.le_of_eq h.ready.depth.symm⟩ h.reply

#print axioms Prepared.offerAt
#print axioms Prepared.convertAt
#print axioms Prepared.parentPassage
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
