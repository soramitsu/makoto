import ResidualCheckedTree

/-!
The conservation, priority and overflow arguments follow the slow row
proof in DeferredSlow. The measured path has its own registers, branch
tests and stores, evaluated in ResidualCheckedTree.lifted.
-/
namespace NiuePay.A64.Residual.Checked
open NiuePay.Batch
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def deliver (n : Lengths) (i : Word) (result : Totals × Nat) : Option Adaptive.Stop :=
  if result.2 = 0 then commit n i result.1 else reject result.1 i result.2

private theorem delivered (n : Lengths) (d : Totals) (i : Word) (r : Row) :
    deliver n i (step d r) = some (Adaptive.tag false (Deferred.slowSpec n d i r)) := by
  unfold Deferred.slowSpec
  cases step d r with
  | mk t rc =>
    by_cases status : rc = 0 <;> by_cases last : n.kind = i + 1 <;>
      simp only [deliver, commit, status, show i + 1 = n.kind ↔ n.kind = i + 1 from eq_comm,
        last, if_true, if_false, eq_self] <;> rfl

private theorem counter (x : Word) : x + 1 = 0 ↔ x = top := by
  rw [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_eq (x := x) (y := top)]
  change (x.toNat + 1) % 18446744073709551616 = 0 ↔ x.toNat = 18446744073709551615
  omega

private theorem high (hi lo v : Word) : bump hi lo v = upper hi lo v := by
  unfold bump upper
  rw [Nat.add_comm v.toNat, ite_not]
  split <;> simp

private theorem overflow (hi lo v : Word) : overflowed hi lo v ↔ ¬ fits hi lo v := by
  have eq : overflowed hi lo v ↔ (¬ v.toNat + lo.toNat < 2^64) ∧ hi = top := by
    unfold overflowed
    split
    · exact iff_of_true (by decide) (by assumption)
    · exact iff_of_false (by decide) (by assumption)
  rw [eq]
  simp [fits, Nat.add_comm v.toNat, not_or]

private theorem validation (r : Row) (bad : Word) :
    validateSum r bad =
    if r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s then bad.toNat else 1 := by
  by_cases ok : r.c.toNat + r.w.toNat < 2^64 <;>
    by_cases same : r.w + r.c = r.s <;> simp [validateSum, Nat.add_comm r.w.toNat, ok, same]

private theorem splitAnd {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p ∧ q then x else y) = if p then (if q then x else y) else y := by
  by_cases a : p <;> simp [a]

private theorem chargeEq (n : Lengths) (d : Totals) (i : Word) (r : Row) (k : r.k = 0) :
    charge n d i r = deliver n i (step d r) := by
  have order : (fits d.sh d.sl r.s ∧ fits d.ch d.cl r.c ∧ fits d.wh d.wl r.w) ↔
      (fits d.wh d.wl r.w ∧ fits d.sh d.sl r.s ∧ fits d.ch d.cl r.c) :=
    ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  simp only [charge, step, k, eq_self, if_true, ← balanced, order, maintenanceMask, overflow,
    counter, high, ite_not, splitAnd, apply_ite (deliver n i)]
  by_cases ok : r.s - r.c = r.w <;> simp only [ok, if_true, if_false] <;> rfl

private theorem payEq (n : Lengths) (d : Totals) (i : Word) (r : Row) (k : r.k = 1) :
    transfer n d i r = deliver n i (step d r) := by
  by_cases zero : r.w = 0
  · have test : (r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s) ↔ r.s = r.c := by
      simp [zero, show r.c.toNat < 18446744073709551616 from r.c.isLt, eq_comm]
    simp only [transfer, if_pos zero, step, k, BitVec.reduceEq, eq_self,
      if_true, if_false, test, paymentMask, overflow, counter, high, ite_not,
      ne_eq, splitAnd, apply_ite (deliver n i)]
    by_cases conserved : r.s = r.c <;> simp only [conserved, eq_self, if_true, if_false] <;> rfl
  · simp only [transfer, validation, step, k, BitVec.reduceEq, eq_self,
      if_true, if_false, zero, and_false, false_and]
    split <;> rfl

private theorem refineTree (n : Lengths) (d : Totals) (i : Word) (r : Row) :
    decision n d i r = deliver n i (step d r) := by
  have kindZero : byte r.k = 0 ↔ r.k = 0 := by
    rw [← BitVec.toNat_inj, byteNat, ← BitVec.toNat_inj (x := r.k)]
    rfl
  simp only [decision, cbByte, kindZero, kindOne]
  split
  · apply payEq; assumption
  split
  · apply chargeEq; assumption
  simp only [validation, step, *, if_false]
  split <;> rfl

/-- One checked row, with the actual cut's writeback, restoration after
a refused charge, or all twelve live words for the next checked row. -/
theorem checkedEq (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    checked n s d i r = some (Adaptive.tag false (Deferred.slowSpec n d i r)) := by
  rw [lifted, refineTree, delivered]

#print axioms checkedEq
end NiuePay.A64.Residual.Checked
