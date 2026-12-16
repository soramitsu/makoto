import CoreRow
import Execution
import Timed

namespace NiuePay.A64
open NiuePay.Batch

/-- An outer none is a fault. For an arbitrary initial record and lengths,
both interpretations reach the same unique return without such a fault. -/
theorem coreExecution (n : Lengths) (caller : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    let core := coreMachine n caller rows
    let machine := decodedMachine linkedBytes n caller rows
    ∃ out, core.returns .entry out ∧ machine.returns .entry out ∧
      (∀ other, core.returns .entry other → out = other) ∧
      (∀ other, machine.returns .entry other → out = other) ∧ BatchPost n caller rows out := by
  rw [decoded]
  exact coreLinkedBatch n caller rows size

abbrev Engine := Lengths → Totals → List Row → Machine Totals (Phase Totals)

/-- One successful wrapper check, the selected column slices, and the
actual success code and accepted length required by the closure. -/
inductive Runs (engine : Engine) (n : Lengths) (rows : List Row) :
    Totals → List (Word × Word) → Totals → Prop where
  | nil (t) : Runs engine n rows t [] t
  | cons {lo hi count t u tail final} :
      wrapper n lo hi = some count →
      (engine ⟨count, count, count, count, count, count, count, count⟩ t
        ((rows.drop lo.toNat).take count.toNat)).returns .entry ⟨u, hi - lo, 0⟩ →
      Runs engine n rows u tail final → Runs engine n rows t ((lo, hi) :: tail) final

theorem transferCalls {n : Lengths} {rows : List Row} {initial final : Totals}
    {ranges : List (Word × Word)} (size : rows.length = n.kind.toNat)
    (calls : Runs (decodedMachine linkedBytes) n rows initial ranges final) :
    Runs coreMachine n rows initial ranges final ∧ CheckedCalls n rows initial ranges final := by
  induction calls with
  | nil t => exact ⟨.nil t, .nil t⟩
  | @cons lo hi count t u tail final check run _ ih =>
    have length : ((rows.drop lo.toNat).take count.toNat).length = count.toNat := by
      rw [wrapperGuard] at check
      split at check
      · rename_i good
        cases Option.some.inj check
        have high := good.2.2.1
        rw [List.length_take, List.length_drop, size,
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr good.1), Nat.min_eq_left (by omega)]
      · contradiction
    obtain ⟨out, result, _, _, unique, _⟩ :=
      coreExecution ⟨count, count, count, count, count, count, count, count⟩ t
        ((rows.drop lo.toNat).take count.toNat) (fun _ => length)
    rw [unique _ run] at result
    refine ⟨.cons check result ih.1, .cons ?_ ih.2⟩
    unfold WrappedCall
    rw [check]
    rw [decoded] at run
    exact run

/-- A successful sequence of the observed sixteen ranges has a matching
Core run with the same final record and exact, conserved mathematical sums. -/
theorem executedMillion {n : Lengths} {rows : List Row} {final : Totals}
    (size : rows.length = n.kind.toNat) (million : rows.length = 1000000)
    (calls : Runs (decodedMachine linkedBytes) n rows blank measuredRanges final) :
    Runs coreMachine n rows blank measuredRanges final ∧
    Exact step blank rows ⟨final, n.kind, 0⟩ ∧ (∀ r ∈ rows, r.valid) ∧
    Sums blank final (fun weight => (rows.map weight).sum) ∧
    wide final.ch final.cl + wide final.wh final.wl = wide final.sh final.sl := by
  obtain ⟨core, checked⟩ := transferCalls size calls
  exact ⟨core, timedSuccess size million checked⟩

#print axioms coreExecution
#print axioms executedMillion
end NiuePay.A64
