import RoomCore
import PayBridge
import RecordMemory

/-!
The new Core is compared with previously executed machine images and the
mathematical specification. This module does not execute the new loops.
The record model materializes a completed result with ordinary stores.
-/
namespace NiuePay.A64
open NiuePay.Batch

theorem checkedLoop : roomLoop step = decodedMachine linkedBytes := by
  funext n t rows
  rw [decoded, entryCorrect, show advance n = referenceIteration step n from
    funext fun i => funext fun u => funext fun r => iterationCorrect n i u r]
  rfl

/-- The selector and both Core loops return the same complete observable
result as each of the three earlier Core and ARM64 pairs. -/
theorem roomAgreement (n : Lengths) (t : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, BatchPost n t rows out ∧
      (roomCoreMachine n t rows).returns .entry out ∧
      (∀ other, (roomCoreMachine n t rows).returns .entry other → out = other) ∧
      ∀ m ∈ [payMachine, payDecodedMachine payBytes, coreMachine, carryMachine,
             decodedMachine linkedBytes, carryDecodedMachine carryBytes],
        (m n t rows).returns .entry out ∧
        (∀ other, (m n t rows).returns .entry other → out = other) := by
  obtain ⟨out, post, previous⟩ := sixWay n t rows size
  obtain ⟨next, _, run, _, slow, _⟩ := roomCoreBatch n t rows size
  rw [checkedLoop] at slow
  have same : out = next := (previous (decodedMachine linkedBytes) (by simp)).2 _ slow
  subst next
  exact ⟨out, post, run, fun _ h => run.unique h, previous⟩

open ColumnMemory RecordMemory in
/-- An arbitrary caller record can be read and the result written in any
order. This also covers a nonempty prefix followed by an invalid receipt. -/
theorem roomStored {mem : Memory} {p : Word} {t : Totals} (input : Represents mem p t)
    (n : Lengths) (rows : List Row) (size : n.valid → rows.length = n.kind.toNat)
    {order : List Nat} (perm : order.Perm slots) :
    readTotals mem p = some t ∧
    ∃ out, (roomCoreMachine n t rows).returns .entry out ∧ BatchPost n t rows out ∧
      readTotals (writeFields mem p out.totals order) p = some out.totals ∧
      ∀ q, ¬(totalsArea p).contains q → writeFields mem p out.totals order q = mem q := by
  obtain ⟨out, post, run, _⟩ := roomAgreement n t rows size
  have store := orderedWriteback input.toValid mem out.totals perm
  exact ⟨input.read, out, run, post, store.2⟩

/-- Every accepted call re-evaluates the capacity test with its own initial
record. Consecutive calls need not choose the same path. -/
inductive RoomRuns (n : Lengths) (rows : List Row) :
    Totals → List (Word × Word) → Totals → Prop where
  | nil (t) : RoomRuns n rows t [] t
  | cons {lo hi count t u tail final} :
      wrapper n lo hi = some count →
      (roomCoreMachine (ColumnMemory.sliceLengths count) t
        ((rows.drop lo.toNat).take count.toNat)).returns .entry ⟨u, hi - lo, 0⟩ →
      RoomRuns n rows u tail final → RoomRuns n rows t ((lo, hi) :: tail) final

theorem roomCalls {n : Lengths} {rows : List Row} {initial final : Totals}
    {ranges : List (Word × Word)} (size : rows.length = n.kind.toNat)
    (calls : RoomRuns n rows initial ranges final) :
    Runs (decodedMachine linkedBytes) n rows initial ranges final := by
  induction calls with
  | nil t => exact .nil _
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
    obtain ⟨out, _, core, _, slow, _⟩ := roomCoreBatch (ColumnMemory.sliceLengths count) t
      ((rows.drop lo.toNat).take count.toNat) (fun _ => length)
    rw [checkedLoop, core.unique run] at slow
    exact .cons check slow ih

theorem roomMillion {n : Lengths} {rows : List Row} {final : Totals}
    (size : rows.length = n.kind.toNat) (million : rows.length = 1000000)
    (calls : RoomRuns n rows blank measuredRanges final) :
    Runs coreMachine n rows blank measuredRanges final ∧
    Exact step blank rows ⟨final, n.kind, 0⟩ ∧ (∀ r ∈ rows, r.valid) ∧
    Sums blank final (fun weight => (rows.map weight).sum) ∧
    wide final.ch final.cl + wide final.wh final.wl = wide final.sh final.sl :=
  executedMillion size million (roomCalls size calls)

#print axioms roomAgreement
#print axioms roomStored
#print axioms roomMillion
end NiuePay.A64
