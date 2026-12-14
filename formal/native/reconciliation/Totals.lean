import Spec

/-!
Exact count and amount projections for the accepted batch prefix. All seven
equalities use natural numbers, so they distinguish a carry from a wrap.
-/
namespace NiuePay.Batch

def wide (hi lo : Word) : Nat := hi.toNat * 2^64 + lo.toNat

private theorem bump {w : Word} (notFull : w ≠ top) :
    (w + 1).toNat = w.toNat + 1 := by
  have ne : w.toNat ≠ 2^64 - 1 := fun h => notFull (BitVec.eq_of_toNat_eq h)
  have := w.isLt
  rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem addWide {hi lo v : Word} (ok : fits hi lo v) :
    wide (upper hi lo v) (v + lo) = wide hi lo + v.toNat := by
  unfold wide upper
  rw [BitVec.toNat_add, Nat.add_comm v.toNat]
  split
  · rename_i noCarry
    rw [Nat.mod_eq_of_lt noCarry, Nat.add_assoc]
  · rename_i carry
    have low := lo.isLt
    have val := v.isLt
    rw [bump (Or.resolve_left ok carry), Nat.mod_eq_sub_mod (Nat.le_of_not_gt carry),
        Nat.mod_eq_of_lt (by omega)]
    omega

def Row.valid (r : Row) : Prop :=
  r.c.toNat + r.w.toNat = r.s.toNat ∧
    ((r.k = 0 ∧ maintenanceFlags r.f ∧ r.n = 0) ∨
     (r.k = 1 ∧ paymentFlags r.f ∧ r.w = 0 ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c))

/-- The same equations apply to a single committed row and to a sum of rows.
The payment count is the sum of qualifying payments, distinct from receipts. -/
structure Sums (t u : Totals) (sum : (Row → Nat) → Nat) : Prop where
  maintenanceReceipts : u.m.toNat = t.m.toNat + sum (fun r => if r.k = 0 then 1 else 0)
  scheduled : wide u.sh u.sl = wide t.sh t.sl + sum (fun r => if r.k = 0 then r.s.toNat else 0)
  collected : wide u.ch u.cl = wide t.ch t.cl + sum (fun r => if r.k = 0 then r.c.toNat else 0)
  waived : wide u.wh u.wl = wide t.wh t.wl + sum (fun r => if r.k = 0 then r.w.toNat else 0)
  paymentReceipts : u.p.toNat = t.p.toNat + sum (fun r => if r.k = 1 then 1 else 0)
  qualifying : wide u.qh u.ql = wide t.qh t.ql + sum (fun r => if r.k = 1 then r.n.toNat else 0)
  paymentCollected : wide u.ph u.pl = wide t.ph t.pl + sum (fun r => if r.k = 1 then r.c.toNat else 0)

private theorem posted {t u : Totals} {r : Row} (ok : step t r = (u, 0)) :
    r.valid ∧ Sums t u (fun weight => weight r) := by
  unfold step at ok
  split at ok
  case isFalse => simp at ok
  rename_i checks
  have amounts : r.c.toNat + r.w.toNat = r.s.toNat := by
    rw [← checks.2, BitVec.toNat_add, Nat.add_comm r.w.toNat, Nat.mod_eq_of_lt checks.1]
  split at ok
  · rename_i kind
    split at ok
    case isFalse => simp at ok
    rename_i flags
    split at ok
    case isTrue => simp at ok
    rename_i count
    split at ok
    case isFalse => simp at ok
    rename_i sums
    cases ok
    refine ⟨⟨amounts, .inl ⟨kind, flags⟩⟩, ?_⟩
    constructor <;> simp only [maintenance, kind, bump count, addWide sums.1,
      addWide sums.2.1, addWide sums.2.2] <;> simp
  · split at ok
    case isFalse => simp at ok
    rename_i kind
    split at ok
    case isFalse => simp at ok
    rename_i flags
    split at ok
    case isTrue => simp at ok
    rename_i count
    split at ok
    case isFalse => simp at ok
    rename_i sums
    cases ok
    refine ⟨⟨amounts, .inr ⟨kind, flags⟩⟩, ?_⟩
    constructor <;> simp only [payment, kind, bump count, addWide sums.1, addWide sums.2] <;> simp

variable {t : Totals} {rows : List Row} {out : Outcome Totals}

theorem Exact.totals (run : Exact step t rows out) :
    Sums t out.totals (fun weight => ((rows.take out.accepted.toNat).map weight).sum) := by
  constructor
  · exact run.projection (fun s => s.m.toNat) _ (fun _ _ _ h => (posted h).2.maintenanceReceipts)
  · exact run.projection (fun s => wide s.sh s.sl) _ (fun _ _ _ h => (posted h).2.scheduled)
  · exact run.projection (fun s => wide s.ch s.cl) _ (fun _ _ _ h => (posted h).2.collected)
  · exact run.projection (fun s => wide s.wh s.wl) _ (fun _ _ _ h => (posted h).2.waived)
  · exact run.projection (fun s => s.p.toNat) _ (fun _ _ _ h => (posted h).2.paymentReceipts)
  · exact run.projection (fun s => wide s.qh s.ql) _ (fun _ _ _ h => (posted h).2.qualifying)
  · exact run.projection (fun s => wide s.ph s.pl) _ (fun _ _ _ h => (posted h).2.paymentCollected)

theorem Exact.validRows (run : Exact step t rows out) :
    ∀ r ∈ rows.take out.accepted.toNat, r.valid := by
  exact run.every Row.valid (fun _ _ _ h => (posted h).1)

/-- Preserve the initial discrepancy, even if the input totals were unbalanced. -/
theorem Exact.conserves (run : Exact step t rows out) :
    wide out.totals.ch out.totals.cl + wide out.totals.wh out.totals.wl + wide t.sh t.sl =
    wide t.ch t.cl + wide t.wh t.wl + wide out.totals.sh out.totals.sl := by
  rw [run.totals.collected, run.totals.waived, run.totals.scheduled]
  have valid := run.validRows
  generalize rows.take out.accepted.toNat = accepted at valid ⊢
  induction accepted with
  | nil => simp
  | cons r rest ih =>
    have conserved := (valid r (by simp)).1
    have recResult := ih (fun x hx => valid x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    by_cases kind : r.k = 0 <;> simp only [kind, ↓reduceIte] <;> omega

/-- Error classes at the first uncommitted row, in record_one code order. -/
inductive Failure (t : Totals) (r : Row) : Nat → Prop where
  | mismatch (h : r.c.toNat + r.w.toNat ≠ r.s.toNat) : Failure t r 1
  | maintenance (k : r.k = 0) (h : ¬(maintenanceFlags r.f ∧ r.n = 0)) : Failure t r 2
  | payment (k : r.k = 1)
      (h : ¬(paymentFlags r.f ∧ r.w = 0 ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c)) :
      Failure t r 3
  | counter (h : t.m = top ∨ t.p = top) : Failure t r 4
  | amount (h : t.sh = top ∨ t.ch = top ∨ t.wh = top ∨ t.qh = top ∨ t.ph = top) :
      Failure t r 5
  | kind (h : r.k.toNat > 1) : Failure t r 6

private theorem failed {r : Row} {code : Nat} (bad : step t r = (t, code)) (nz : code ≠ 0) :
    Failure t r code := by
  unfold step at bad
  split at bad
  case isFalse =>
    rename_i mismatch
    cases bad
    apply Failure.mismatch
    intro eq
    have bound : r.c.toNat + r.w.toNat < 2^64 := eq.symm ▸ r.s.isLt
    apply mismatch
    refine ⟨bound, BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_add, Nat.add_comm r.w.toNat, Nat.mod_eq_of_lt bound, eq]
  split at bad
  · rename_i kind
    split at bad
    case isFalse => cases bad; exact .maintenance kind (by assumption)
    split at bad
    case isTrue => cases bad; exact .counter (.inl (by assumption))
    split at bad
    case isTrue => exact (nz (Prod.mk.inj bad).2.symm).elim
    rename_i overflow
    cases bad
    apply Failure.amount
    apply Classical.byContradiction
    intro none
    simp only [not_or] at none
    exact overflow ⟨.inr none.1, .inr none.2.1, .inr none.2.2.1⟩
  · split at bad
    case isFalse =>
      rename_i notZero notOne
      cases bad
      apply Failure.kind
      have zero : r.k.toNat ≠ 0 := fun h => notZero (BitVec.eq_of_toNat_eq h)
      have one : r.k.toNat ≠ 1 := fun h => notOne (BitVec.eq_of_toNat_eq h)
      omega
    rename_i kind
    split at bad
    case isFalse => cases bad; exact .payment kind (by assumption)
    split at bad
    case isTrue => cases bad; exact .counter (.inr (by assumption))
    split at bad
    case isTrue => exact (nz (Prod.mk.inj bad).2.symm).elim
    rename_i overflow
    cases bad
    apply Failure.amount
    apply Classical.byContradiction
    intro none
    simp only [not_or] at none
    exact overflow ⟨.inr none.2.2.2.1, .inr none.2.2.2.2⟩

theorem Exact.failure (run : Exact step t rows out) (nz : out.code ≠ 0) :
    ∃ r, rows[out.accepted.toNat]? = some r ∧ Failure out.totals r out.code := by
  obtain ⟨done, rest, rfl, used, _, stop⟩ := run
  cases rest with
  | nil => exact (nz stop).elim
  | cons r tail =>
    refine ⟨r, ?_, failed stop.2.2 nz⟩
    rw [List.getElem?_append_right (Nat.le_of_eq used), ← used, Nat.sub_self]
    rfl

/-- This also covers invalid batch shapes. They cause code 7, no accepted rows
and no change to the totals. The seven sums then range over the empty list. -/
structure BatchPost (n : Lengths) (initial : Totals) (rows : List Row) (out : Outcome Totals) :
    Prop where
  shape : (¬n.valid ∧ out = ⟨initial, 0, 7⟩) ∨ (n.valid ∧ Exact step initial rows out)
  bounds : out.code ≤ 7 ∧ out.accepted.toNat ≤ n.kind.toNat
  complete : out.code = 0 ↔ n.valid ∧ out.accepted.toNat = n.kind.toNat
  invalid : out.code = 7 ↔ ¬n.valid
  refused : out.code ≠ 0 → out.code ≠ 7 → n.valid ∧ out.accepted.toNat < n.kind.toNat ∧
    ∃ r, rows[out.accepted.toNat]? = some r ∧ Failure out.totals r out.code
  validRows : ∀ r ∈ rows.take out.accepted.toNat, r.valid
  totals : Sums initial out.totals (fun weight => ((rows.take out.accepted.toNat).map weight).sum)
  conserves : wide out.totals.ch out.totals.cl + wide out.totals.wh out.totals.wl +
    wide initial.sh initial.sl = wide initial.ch initial.cl + wide initial.wh initial.wl +
    wide out.totals.sh out.totals.sl

/-- A finite run, a unique result, and the complete source postcondition. -/
def BatchResult (entry : Exit Totals) (iteration : Word → Totals → Row → Exit Totals)
    (n : Lengths) (initial : Totals) (rows : List Row) : Prop :=
  let m := batchMachine entry iteration rows
  ∃ out, m.returns .entry out ∧ (∀ other, m.returns .entry other → out = other) ∧
    BatchPost n initial rows out

theorem batchResult {n : Lengths} {initial : Totals} {rows : List Row}
    (entry : Exit Totals) (iteration : Word → Totals → Row → Exit Totals)
    (he : entry = referenceEntry n initial)
    (hi : ∀ i t row, i.toNat < n.kind.toNat → rows[i.toNat]? = some row →
      iteration i t row = referenceIteration step n i t row)
    (size : n.valid → rows.length = n.kind.toNat) : BatchResult entry iteration n initial rows := by
  obtain ⟨out, returns, shape⟩ := recordBatchPure entry iteration he hi stepLaw size
  refine ⟨out, returns, fun _ other => returns.unique other, ?_⟩
  rcases shape with ⟨bad, rfl⟩ | ⟨good, run⟩
  · refine ⟨.inl ⟨bad, rfl⟩, by simp, by simp [bad], by simp [bad], by simp, by simp, ?_, rfl⟩
    constructor <;> simp
  · obtain ⟨code, length, full⟩ := run.bounds
    rw [size good] at length full
    refine ⟨.inr ⟨good, run⟩, ⟨by omega, length⟩, by simpa [good] using full,
      ?_, ?_, run.validRows, run.totals, run.conserves⟩
    · simp only [good, not_true_eq_false, iff_false]; omega
    · intro nz _
      exact ⟨good, by omega, run.failure nz⟩

#print axioms batchResult
#print axioms Exact.totals
#print axioms Exact.validRows
#print axioms Exact.conserves

end NiuePay.Batch
