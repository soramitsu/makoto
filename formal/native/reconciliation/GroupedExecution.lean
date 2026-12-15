import GroupedIteration
import GroupedCore
import RoomExecution

/-!
The grouped executable checks maintenance by subtracting collected from
scheduled, and checks the waived total first in the checked loop. Compare
both complete decoded trees with Room's before lifting them to paths.
-/
namespace NiuePay.A64.Grouped
open NiuePay.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Mask errors take precedence only after conservation holds. Both borrow
and a wrong difference return code 1, even for an invalid mask. -/
private theorem conservation (s c w : Word) (mask : Prop) [Decidable mask]
    (t : Totals) (i : Word) (next : Exit Totals) :
    (if s < c then Exit.ret ⟨t, i, 1⟩ else
       if s - c = w ∧ mask then next else .ret ⟨t, i, if s - c = w then 2 else 1⟩) =
    (if c.toNat + w.toNat < 2^64 then
       if w + c = s ∧ mask then next else .ret ⟨t, i, if w + c = s then 2 else 1⟩
     else .ret ⟨t, i, 1⟩) := by
  have sub (ok : ¬s < c) : s - c = w ↔ c.toNat + w.toNat = s.toNat := by
    rw [BitVec.lt_def] at ok
    rw [← BitVec.toNat_inj, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega
  have add (ok : c.toNat + w.toNat < 2^64) : w + c = s ↔ c.toNat + w.toNat = s.toNat := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add, Nat.add_comm, Nat.mod_eq_of_lt ok]
  by_cases borrow : s < c
  · rw [if_pos borrow]
    by_cases fit : c.toNat + w.toNat < 2^64
    · have wrong : ¬w + c = s := by
        rw [add fit]
        rw [BitVec.lt_def] at borrow
        omega
      simp only [fit, wrong, if_true, false_and, if_false]
    · rw [if_neg fit]
  · rw [if_neg borrow]
    by_cases fit : c.toNat + w.toNat < 2^64
    · simp only [fit, if_true, sub borrow, add fit]
    · have wrong : ¬s - c = w := by
        rw [sub borrow]
        omega
      simp only [fit, wrong, false_and, if_false]

private theorem reorder (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (success failure : Exit Totals) :
    (if p then if q then if r then success else failure else failure else failure) =
    (if q then if r then if p then success else failure else failure else failure) := by
  by_cases h : p <;> simp [h]

theorem sameFast (n : Lengths) (i : Word) (t : Totals) (r : Row) :
    fastTree n i t r = Room.fastTree n i t r := by
  unfold fastTree Room.fastTree
  rw [conservation r.s r.c r.w _ t i]

theorem sameSlow (n : Lengths) (i : Word) (t : Totals) (r : Row) :
    slowTree n i t r = Room.slowTree n i t r := by
  unfold slowTree Room.slowTree
  rw [conservation r.s r.c r.w _ t i,
    reorder (t.wh.toNat + (if t.wl.toNat + r.w.toNat < 2^64 then 0 else 1) < 2^64)
      (t.sh.toNat + (if t.sl.toNat + r.s.toNat < 2^64 then 0 else 1) < 2^64)
      (t.ch.toNat + (if t.cl.toNat + r.c.toNat < 2^64 then 0 else 1) < 2^64)]

theorem sameIteration (fast : Bool) (n : Lengths) (i : Word) (t : Totals) (r : Row) :
    iteration fast n i t r = Room.iteration fast n i t r := by
  cases fast
  · rw [liftedSlow, Room.liftedSlow, sameSlow]
  · rw [liftedFast, Room.liftedFast, sameFast]

private def ofCut : Cut → RoomPhase
  | .done out => .returned out
  | .loop fast i t => .head fast i t

private def keep (fast : Bool) : Phase Totals → RoomPhase
  | .entry => .entry
  | .returned out => .returned out
  | .head i t => .head fast i t

def machine (n : Lengths) (caller : Totals) (read : Word → Totals → Option Row) :
    Machine Totals RoomPhase where
  next
    | .entry => (entry n caller).map ofCut
    | .head fast i t => (read i t).bind fun r =>
        (iteration fast n i t r).map fun e => keep fast e.phase
    | .returned _ => none
  head h i t := ∃ fast, h = .head fast i t
  observe
    | .returned out => some out
    | _ => none

def linked (n : Lengths) (caller : Totals) (rows : List Row) :=
  machine n caller fun i _ => rows[i.toNat]?

/-- Equality includes arbitrary readers, faults, and unreachable phases. -/
theorem sameMachine : machine = Room.machine := by
  funext n caller read
  unfold machine Room.machine
  congr 1
  funext h
  cases h with
  | returned => rfl
  | entry =>
    simp only [selector, Room.selector]
    split
    · split
      · rfl
      · split <;> rfl
    · rfl
  | head fast i t =>
    simp only [sameIteration]
    rfl

theorem sameLinked : linked = Room.linked := by
  unfold linked Room.linked
  rw [sameMachine]

/-- All lengths, including zero and mismatches, and every refused prefix. -/
theorem execution (n : Lengths) (caller : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, BatchPost n caller rows out ∧
      (groupedCoreMachine n caller rows).returns .entry out ∧
      (linked n caller rows).returns .entry out ∧
      ∀ other, (groupedCoreMachine n caller rows).returns .entry other ∨
        (linked n caller rows).returns .entry other → out = other := by
  rw [groupedCoreMachineEq, sameLinked]
  exact Room.execution n caller rows size

#print axioms sameIteration
#print axioms sameMachine
#print axioms execution
end NiuePay.A64.Grouped
