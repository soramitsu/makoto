import HostTaskClockDenySteps

/-! A denied spawn creates no worker. The only task closes the
    rejected socket, publishes a failed-spawn increment, and reaches
    the next iteration with both registry cells intact. -/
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
    {x : Delivery} {u : Mutex.Start} {b : Raw.Budget} {n : Nat}

open Choices
variable {y : Denial} {m : Mutex.Machine}

def Delivery.rejected (x : Delivery) (s : Setup) :=
  resultPool s.before x.issued x.child false

def Denial.returned (y : Denial) (s : Setup) (x : Delivery) :=
  (x.rejected s).resume 1 10 y.reply

def Denial.raised (y : Denial) (s : Setup) (x : Delivery) :=
  EchoCounter.after (y.returned s x) 1 10 2 3 .failed y.charge.resume 0

def Denial.table (y : Denial) (s : Setup) (x : Delivery) :=
  (y.raised s x).resume 1 10 y.next

theorem Delivery.solo (x : Delivery) (s : Setup) : Solo (x.rejected s) x.denied :=
  s.alone.resume x.denied

theorem Denial.alone (y : Denial) (s : Setup) (x : Delivery) :
    Solo (y.raised s x) y.after := by
  have sent : Solo (y.returned s x) y.reply := (x.solo s).resume y.reply
  have fired := Again.afterIncrement (r := y.returned s x) (i := 1) (t := 10)
    (d := y.charge) (x := 0)
  exact ⟨fired.1,fun j ne => (fired.2.2.2 j ne).trans (sent.2 j ne)⟩

theorem Denied.chargeOnly (h : Denied bs p a s worker x y)
    (add : m.wrap 3 = AtomicWords.add)
    (go : m.dispatch y.reply = .atomic 2 3 (EchoCounter.op .failed y.charge.resume)) :
    Unique m (y.returned s x) (.running (y.raised s x)) := by
  have sent : Solo (y.returned s x) y.reply := (x.solo s).resume y.reply
  have old : (y.returned s x).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := by
    rw [← h.zero]
    exact s.cells.2.1
  intro t
  rw [(sent.row go).step]
  simp [Again.incremented add old,Denial.raised]

theorem Denied.ready (h : Denied bs p a s worker x y) :
    Cycle.Ready (y.table s x) y.next retryStamp ∧ Solo (y.table s x) y.next ∧
    (y.table s x).cells.read 1 = some ⟨.mutex,2,s.mu⟩ ∧
    (y.table s x).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 1⟩ ∧
    (y.table s x).cells.next = 3 := by
  have sole : Solo (y.table s x) y.next := (y.alone s x).resume y.next
  have fired := Again.afterIncrement (r := y.returned s x) (i := 1) (t := 10)
    (d := y.charge) (x := 0)
  refine ⟨⟨sole.1,h.stamp,h.separate,rfl,?_⟩,sole,
    fired.2.2.1.trans s.cells.1,fired.2.1,rfl⟩
  intro j fresh
  change 2 ≤ j at fresh
  exact sole.2 j (by omega)

theorem Denied.chain (h : Denied bs p a s worker x y)
    (add : m.wrap 3 = AtomicWords.add)
    (convert : m.dispatch x.denied = .next y.reply)
    (charge : m.dispatch y.reply = .atomic 2 3 (EchoCounter.op .failed y.charge.resume))
    (copy : m.dispatch y.after = .next y.next) :
    Forced m (x.rejected s) 3 (.running (y.table s x)) :=
  .step (.step (.step .start ((x.solo s).go convert))
    (h.chargeOnly add charge)) ((y.alone s x).go copy)

def lengthAt (n : Nat) := if n < 64 then 1 else if n < 69 then 2 else 3

theorem Denied.forced (h : Denied bs p a s worker x y) (n : Nat) :
    Forced (checkedMachine p (recap a n) worker) (x.rejected s) (lengthAt n)
      (through 83 n (y.table s x)) := by
  have first := h.convertAt n
  have second := h.chargeAt n
  by_cases converted : 64 ≤ n
  · rw [if_pos converted] at first
    have sent : Solo (y.returned s x) y.reply := (x.solo s).resume y.reply
    have ready : Forced (checkedMachine p (recap a n) worker) (x.rejected s) 1
        (.running (y.returned s x)) := .step .start ((x.solo s).go first)
    rw [lengthAt,if_neg (by omega)]
    by_cases raised : 69 ≤ n
    · rw [if_pos raised] at second
      rw [if_neg (by omega)]
      have third := h.copyAt raised
      by_cases final : 83 ≤ n
      · rw [if_pos final] at third
        rw [through,if_neg (by omega)]
        exact h.chain rfl first second third
      rw [if_neg final] at third
      rw [through,if_pos (by omega)]
      exact .step (.step ready (h.chargeOnly rfl second)) (stopped (y.alone s x) third)
    rw [if_neg raised] at second
    rw [if_pos (by omega),through,if_pos (by omega)]
    exact .step ready (stopped sent second)
  rw [if_neg converted] at first
  rw [lengthAt,if_pos (by omega),through,if_pos (by omega)]
  exact .step .start (stopped (x.solo s) first)

#print axioms Delivery.solo
#print axioms Denial.alone
#print axioms Denied.chargeOnly
#print axioms Denied.ready
#print axioms Denied.chain
#print axioms Denied.forced
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
