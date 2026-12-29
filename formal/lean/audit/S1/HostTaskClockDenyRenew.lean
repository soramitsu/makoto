import HostTaskClockDenyResult
import HostTaskClockRenewFork

/-! Under renewed service, the first denied socket needs two ticks
    for conversion, five for the counter and fourteen to copy again.
    Keep both grant obligations and the full new denial suffix. -/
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

variable {y : Denial} {minimum slice : Nat} {f : Func}

theorem Denied.newChain (h : Denied bs p a s worker x y) (size : 5 ≤ slice)
    (minimum : Nat) :
    Choices.Forced (renew p a minimum slice worker) (x.rejected s) 3
      (through 83 (max minimum (69 + slice)) (y.table s x)) := by
  let m := renew p a minimum slice worker
  have convert : m.dispatch x.denied = .next y.reply := by
    have first := h.convertAt (allowedUntil minimum slice x.denied)
    have time := (included x.denied minimum slice).2
    have cost : x.denied.ctrl.ticks = 62 := h.prepared.cost
    rw [cost] at time
    rw [if_pos (by omega)] at first
    exact first
  have charge : m.dispatch y.reply = .atomic 2 3 (EchoCounter.op .failed y.charge.resume) := by
    have second := h.chargeAt (allowedUntil minimum slice y.reply)
    have time := (included y.reply minimum slice).2
    rw [h.received.1] at time
    rw [if_pos (by omega)] at second
    exact second
  have allowed : allowedUntil minimum slice y.after = max minimum (69 + slice) := by
    rw [allowedUntil,h.counted.1]
  have copy : m.dispatch y.after =
      if 83 ≤ max minimum (69 + slice) then .next y.next else .fault .limit := by
    rw [← allowed]
    exact h.copyAt (n := allowedUntil minimum slice y.after) (by rw [allowed];omega)
  unfold through
  split
  · rw [if_neg (by omega)] at copy
    have prefixRun : Choices.Forced m (x.rejected s) 1 (.running (y.returned s x)) :=
      .step .start ((x.solo s).go convert)
    exact .step (.step prefixRun (h.chargeOnly (m := m) rfl charge)) (stopped (y.alone s x) copy)
  rw [if_pos (by omega)] at copy
  exact h.chain (m := m) rfl convert charge copy

theorem Denied.newDuties (h : Denied bs p a s worker x y) (size : 5 ≤ slice)
    (minimum : Nat) :
    duties p a s worker x minimum slice ↔
      (83 ≤ minimum ∨ 14 ≤ slice) ∧ restarts (renew p a minimum slice worker) s x y := by
  have first := advanceSafe (h.newChain size minimum)
  have reach : 83 ≤ max minimum (69 + slice) ↔ 83 ≤ minimum ∨ 14 ≤ slice := by omega
  rw [reach] at first
  exact (and_congr first Iff.rfl).trans and_assoc

theorem Denied.uniform [Meaning] (h : Denied bs p a s worker x y)
    (valid : HostReserve.VC.Package.Echo.Entrants.check p = true)
    (slot : p.fns[10]? = some f) (out : f.ensures = [])
    (start : 57 ≤ minimum) (size : 5 ≤ slice) :
    (∀ n, Coverage.Result p (recap a n) f (renew p a minimum slice worker) true
        (Dispatch.read bs (recap a n))) ↔
      (83 ≤ minimum ∨ 14 ≤ slice) ∧ restarts (renew p a minimum slice worker) s x y := by
  rw [h.prepared.ready.uniform (slice := slice) (worker := worker) valid slot out start (by omega),
    h.prepared.dutiesIff valid size,h.newDuties size]

#print axioms Denied.newChain
#print axioms Denied.newDuties
#print axioms Denied.uniform
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
