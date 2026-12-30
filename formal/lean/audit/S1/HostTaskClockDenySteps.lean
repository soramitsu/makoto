import HostTaskClockDenyIncrement

/-! Compute all three dispatches after a first denial. Ordinary
    conversion needs tick 64, the counter selection needs 69, and
    the copied parent is reached exactly at 83. -/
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

variable {y : Denial}

theorem Denied.convertAt (h : Denied bs p a s worker x y) (n : Nat) :
    (checkedMachine p (recap a n) worker).dispatch x.denied =
      if 64 ≤ n then .next y.reply else .fault .limit := by
  have cost : x.denied.ctrl.ticks = 62 := h.prepared.cost
  have low : x.denied.ctrl.ticks < root.budget.steps := by rw [cost];decide
  have away : x.denied.ctrl.ticks ≠ 38 := by rw [cost];decide
  have left : x.denied.aux 1 = none := by
    have ok := h.site
    simp only [socketSite,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
    exact ok.1.1.1.1.2
  have openAt : spent Raw.machine root.budget x.denied.ctrl = false := by
    unfold spent;split <;> simp [low]
  have chosen : Relay.Entry.Socket.action p a.oracle worker x.denied = .next y.reply := by
    simp [Relay.Entry.Socket.action,left,openAt,cost,h.converted]
  have step := socket (a := recap a n) h.site low away h.prepared.ready.depth chosen (by simp)
  rw [step,ordinary,h.received.1]
  split
  · exact covered (by rw [cost];decide) (by assumption)
  exact falls (show 64 > n by omega)

theorem continueAt (valid : plain q = true) (away : q.ctrl.ticks ≠ 38)
    (low : q.ctrl.ticks ≤ 69) :
    (checkedMachine p a worker).dispatch q =
      (ordinary a.budget q ((Again.attempt p a.budget q).getD (.fault .limit))).action := by
  simp only [plain,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at valid
  obtain ⟨⟨⟨⟨⟨⟨who,clear⟩,left⟩,right⟩,here⟩,cut⟩,_⟩ := valid
  have noneAt (b : Raw.Budget) : make p b q = none ∧ wrapper p b q = none := by
    simp [make,wrapper,here]
  have fresh : publication p a.budget q = false := by
    simp [publication,(noneAt _).1,(noneAt _).2]
  have skip : Cycle.extra p a.budget q = none := by
    simp [Cycle.extra,Nat.not_lt_of_ge low,guard]
  have pass : Growth.admission p q = none := by simp [Growth.admission,away,guard]
  have stop : Relay.Entry.Socket.action p a.oracle worker q = .fault .limit := by
    simp [Relay.Entry.Socket.action,clear,cut]
  simp only [checkedMachine,machine,driver,(noneAt _).1,fallback,(noneAt _).2,
    checkedTail,classify,who,bne_self_eq_false,Bool.false_eq_true,ite_false,fresh,left,right,
    Option.isSome_none,Rounds.workerTail,Echo.choices,Growth.connected,pass,Rounds.service,clear,
    Bool.false_and,Cycle.still skip,Again.system,Again.resume,stop]

private theorem floorAt (h : Denied bs p a s worker x y) :
    y.closed.ctrl.ticks = 66 := (Again.releasePath
      (big := Post.longer) ⟨Nat.le_refl _,Nat.le_refl _⟩ h.release).2.2.1

theorem Denied.chargeAt (h : Denied bs p a s worker x y) (n : Nat) :
    (checkedMachine p (recap a n) worker).dispatch y.reply =
      if 69 ≤ n then .atomic 2 3 (EchoCounter.op .failed y.charge.resume)
      else .fault .limit := by
  have cost := h.received.1
  rw [continueAt h.received.2 (by omega) (by omega)]
  let b := (recap a n).budget
  have good : Again.handles y.reply = true := (Bool.and_eq_true_iff.mp h.received.2).2
  have depth : b.depth = retry.depth := h.prepared.ready.depth
  have ready : Post.longer.depth ≤ b.depth := by rw [depth];decide
  have time : y.reply.ctrl.ticks = root.budget.steps := cost
  change (ordinary b y.reply ((Again.attempt p b y.reply).getD (.fault .limit))).action = _
  by_cases enough : 66 ≤ n
  · have price : y.charge.after.ticks = 69 := h.counted.1
    have inc := incrementAt h.debit depth (by rw [floorAt h];exact enough)
    rw [price,show b.steps = n from rfl] at inc
    have paid : Post.longer.steps ≤ b.steps := enough
    by_cases ok : 69 ≤ n
    · rw [if_pos ok] at inc ⊢
      have early : y.reply.ctrl.ticks < b.steps := by rw [cost];exact Nat.lt_of_lt_of_le (by decide) ok
      have room : spent Raw.machine b y.reply.ctrl = false := by
        unfold spent;split <;> simp [early]
      simp [Again.attempt,good,time,ready,paid,guard,h.release,inc,ordinary,room,Decision.action]
    rw [if_neg ok] at inc ⊢
    simp [Again.attempt,good,time,ready,paid,guard,h.release,inc,ordinary,Decision.action]
  have short : ¬ Post.longer.steps ≤ b.steps := enough
  rw [if_neg (by omega)]
  simp [Again.attempt,good,short,guard,ordinary,Decision.action]
  rfl

theorem Denied.copyAt (h : Denied bs p a s worker x y) (paid : 69 ≤ n) :
    (checkedMachine p (recap a n) worker).dispatch y.after =
      if 83 ≤ n then .next y.next else .fault .limit := by
  have cost := h.counted.1
  rw [continueAt h.counted.2.1 (by omega) (by omega)]
  let b := (recap a n).budget
  have good : Again.handles y.after = true := (Bool.and_eq_true_iff.mp h.counted.2.1).2
  have depth : b.depth = retry.depth := h.prepared.ready.depth
  have ready : Post.longer.depth ≤ b.depth := by rw [depth];decide
  have enough : Post.longer.steps ≤ b.steps := Nat.le_trans (by decide) paid
  have time : y.after.ctrl.ticks ≠ root.budget.steps := by rw [cost];decide
  have next := Clock.copyAt h.copy depth (by rw [cost];decide) (by rw [cost];exact paid)
  rw [h.here,show b.steps = n from rfl] at next
  by_cases ok : 83 ≤ n
  · rw [if_pos ok] at next ⊢
    have same : Again.attempt p b y.after = some (.next y.next) := by
      simp [Again.attempt,good,ready,enough,time,guard,h.counted.2.2,next]
    rw [same]
    exact covered (by rw [cost,h.here];decide) (by rw [h.here];exact ok)
  rw [if_neg ok] at next ⊢
  have same : Again.attempt p b y.after = none := by
    simp [Again.attempt,good,ready,enough,time,guard,h.counted.2.2,next]
  rw [same]
  rfl

#print axioms Denied.convertAt
#print axioms continueAt
#print axioms Denied.chargeAt
#print axioms Denied.copyAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
