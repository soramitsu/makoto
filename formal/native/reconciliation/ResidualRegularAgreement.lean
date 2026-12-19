import ResidualRegular

/-! Arithmetic and error precedence of the regular cut. The comparison of
scheduled and collected credits happens before two assessment loads.
A payment may therefore reach code 3 through either refusal path. -/
namespace NiuePay.A64.Residual.Regular
open NiuePay.Batch NiuePay.Batch.DeltaLedger
open Adaptive (Stop tag)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option autoImplicit false

private theorem carryOne (p : Prop) [Decidable p] :
    (if p then (1 : Word) else 0) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

private theorem carryZero (p : Prop) [Decidable p] :
    (if p then (1 : Word) else 0) = 0 ↔ ¬p := by
  by_cases h : p <;> simp [h]

private theorem kindZeroEq (r : Row) : byte r.k = 0 ↔ r.k = 0 := by
  rw [← BitVec.toNat_inj, byteNat, ← BitVec.toNat_inj (x := r.k)]
  rfl

private theorem maintTest (r : Row) :
    goodMaint r = true ↔
      (r.c ≤ r.s ∧ r.s - r.c = r.w) ∧ (maintenanceFlags r.f ∧ r.n = 0) := by
  simp only [goodMaint, Bool.and_eq_true, beq_iff_eq, carryOne, decide_eq_true_eq,
    maintenanceMask]
  exact ⟨fun ⟨⟨⟨z, m⟩, le⟩, eq⟩ => ⟨⟨le, eq⟩, m, z⟩,
         fun ⟨⟨le, eq⟩, m, z⟩ => ⟨⟨⟨z, m⟩, le⟩, eq⟩⟩

private theorem feeEq (r : Row) (eq : r.s = r.c) : fee r = r.c := by
  unfold fee
  split <;> simp only [eq]

private theorem payTest (r : Row) :
    goodPay r = true ↔
      paymentFlags r.f ∧ r.w = 0 ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = fee r := by
  simp only [goodPay, Bool.and_eq_true, beq_iff_eq, paymentMask]
  simp [and_comm, and_left_comm]

private theorem heldEq (d : Totals) (r : Row) (h : r.k = 0) :
    heldWords d r = advance d r := by
  simp [heldWords, advance, h, credit, collected, waived, carryEq, BitVec.add_comm]

private theorem paidEq (d : Totals) (r : Row) (h : r.k ≠ 0) (eq : r.s = r.c) :
    paidWords d r = advance d r := by
  simp only [paidWords, advance, if_neg h, feeEq r eq, payment, creditEq]

private def result (n : Lengths) (s d : Totals) (i : Word) (r : Row) (rc : Nat) :
    Option Stop :=
  if rc = 0 then finish n s (advance d r) i
  else some (.done ⟨publish s d i, i, rc⟩)

private theorem resultEq (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    result n s d i r (code r) = some (tag false (Deferred.fastSpec n s d i r)) := by
  simp only [result, finish, beq_iff_eq, passEq, Deferred.fastSpec,
    eq_comm (a := n.kind) (b := i + 1)]
  split
  · split <;> rfl
  · rfl

private theorem rejectEq (s d : Totals) (i rc : Word) :
    reject s d i rc = some (.done ⟨publish s d i, i, rc.toNat⟩) := by
  rw [reject, refuseEq]

private theorem paid (n : Lengths) (s d : Totals) (i : Word) (r : Row) (h : r.k = 1) :
    decision n s d i r = result n s d i r (code r) := by
  have nz : r.k ≠ 0 := by simp [h]
  simp only [decision, beq_iff_eq, kindOne, if_pos h, verdict, if_neg nz, payTest,
    carryOne, rejectEq]
  by_cases eq : r.s = r.c
  · simp only [feeEq r eq, eq, BitVec.le_refl, true_and, if_true, BitVec.sub_self, paidEq d r nz eq]
    by_cases w : r.w = 0
    · simp only [w, true_and]
      split <;> rfl
    · have z : 0#64 ≠ r.w := Ne.symm w
      simp only [w, z, false_and, and_false, if_false]
      rfl
  · rw [if_neg eq]
    by_cases le : r.c ≤ r.s
    · by_cases diff : r.s - r.c = r.w
      · have w : r.w ≠ 0 := by
          intro z
          exact eq (by simpa [z] using BitVec.sub_eq_iff_eq_add.mp diff)
        simp only [le, diff, w, and_true, false_and, and_false, if_true, if_false]
        rfl
      · simp only [le, diff, and_false, if_true, if_false]
        rfl
    · simp only [le, false_and, if_false]
      rfl

private theorem other (n : Lengths) (s d : Totals) (i : Word) (r : Row) (h : r.k ≠ 1) :
    decision n s d i r = result n s d i r (code r) := by
  simp only [decision, beq_iff_eq, kindOne, if_neg h, verdict, cbByte, kindZeroEq, maintTest,
    carryZero, rejectEq]
  by_cases le : r.c ≤ r.s
  · by_cases diff : r.s - r.c = r.w
    · simp only [le, diff, not_true_eq_false, true_and, if_true, if_false]
      by_cases k : r.k = 0
      · simp only [if_pos k, heldEq d r k]
        split <;> rfl
      · rw [if_neg k, if_neg k]; rfl
    · simp only [le, diff, not_true_eq_false, and_false, false_and, if_false]
      split <;> rfl
  · simp only [le, not_false_eq_true, false_and, if_true, if_false]
    split <;> rfl

theorem regularEq (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    regular n s d i r = some (Adaptive.tag false (Deferred.fastSpec n s d i r)) := by
  rw [regularLifted, ← resultEq]
  by_cases h : r.k = 1
  · exact paid n s d i r h
  · exact other n s d i r h

#print axioms regularEq
end NiuePay.A64.Residual.Regular
