import DeferredPublish

/-! Instruction paths from the live fast cut to a return or backedge. -/
namespace NiuePay.A64.Deferred
open NiuePay.Batch
open NiuePay.Batch.DeltaLedger (advance publish)
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

private def refuse (s d : Totals) (i : Word) (rc : Nat) : Option Stop :=
  some (.done ⟨refusedWords s d (-(s.p+d.m)-i), i, rc⟩)

private def accepted (n : Lengths) (s next : Totals) (i : Word) : Option Stop :=
  if n.kind = i + 1 then some (.done ⟨successWords s next n.kind, n.kind, 0⟩)
  else some (.fast (i + 1) next (reserve s) (-(s.p + next.m) - i - 1))

private def maintain (d : Totals) (r : Row) : Totals :=
  {d with ch := d.ch + bit r.c d.cl, cl := r.c + d.cl,
          wh := d.wh + bit r.w d.wl, wl := r.w + d.wl}

private def pay (d : Totals) (r : Row) : Totals :=
  {d with p := d.p + 1, qh := d.qh + bit r.n d.ql, ql := r.n + d.ql,
          ph := d.ph + bit r.s d.pl, pl := r.s + d.pl}

private def combined (r : Row) (rc : Nat) : Nat :=
  if bit r.w r.c = 0 then (if r.w + r.c = r.s then rc else 1) else 1

private def tree (n : Lengths) (s d : Totals) (i : Word) (r : Row) : Option Stop :=
  let bad := refuse s d i
  if r.k.toNat = 0 then
    if r.c ≤ r.s ∧ r.s - r.c = r.w then
      if r.n = 0 then
        if r.f.toNat % 8 = 4 then accepted n s (maintain d r) i else bad 2
      else bad 2
    else bad 1
  else if r.k.toNat = 1 then
    if r.w = 0 then
      if r.s = r.c ∧ r.f.toNat % 16 = 11 then
        if r.n = 0 then bad 3
        else if r.ac = r.n then
          if r.af = r.s then accepted n s (pay d r) i else bad 3
        else bad 3
      else bad (if r.s = r.c then 3 else 1)
    else bad (combined r 3)
  else bad (combined r 6)

private theorem lifted (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    fastPath code n s d i r = tree n s d i r := by
  rw [show code = fun pc => llvm[pc]? from funext codeEq]
  rfl

private theorem combinedEq (r : Row) (rc : Nat) :
    combined r rc = if r.c ≤ top - r.w ∧ r.c + r.w = r.s then rc else 1 := by
  have le : r.w ≤ top := BitVec.le_def.mpr (Nat.le_of_lt_succ r.w.isLt)
  have fit : r.c ≤ top - r.w ↔ r.w.toNat + r.c.toNat < 2^64 := by
    rw [BitVec.le_def, BitVec.toNat_sub_of_le le]
    change r.c.toNat ≤ 18446744073709551615 - r.w.toNat ↔ _
    omega
  unfold combined
  by_cases ok : r.w.toNat + r.c.toNat < 2^64 <;>
    simp [bitEq, fit, BitVec.add_comm r.c r.w, ok]

private theorem flagsM (x : BitVec 8) : x.toNat % 8 = 4 ↔ maintenanceFlags x := by
  unfold maintenanceFlags
  omega

private theorem flagsP (x : BitVec 8) : x.toNat % 16 = 11 ↔ paymentFlags x := by
  unfold paymentFlags
  omega

private theorem maintainEq (d : Totals) (r : Row) (h : r.k = 0) :
    maintain d r = advance d r := by
  simp only [maintain, advance, h, if_true, DeltaLedger.credit, DeltaLedger.collected,
    DeltaLedger.waived, incEq, roomUpper_eq, BitVec.add_comm r.c d.cl, BitVec.add_comm r.w d.wl]

private theorem payEq (d : Totals) (r : Row) (h : r.k ≠ 0) (ok : r.s = r.c) :
    pay d r = advance d r := by
  simp only [pay, advance, payment, h, if_false, incEq, ok]

private theorem acceptedEq (n : Lengths) (s d : Totals) (i : Word) :
    accepted n s d i = some (pack s
      (if i + 1 = n.kind then .done ⟨publish s d n.kind, n.kind, 0⟩
       else .loop true (i + 1) d)) := by
  by_cases h : i + 1 = n.kind
  · simp only [h, accepted, if_true, pack, successEq]
  · simp only [h, accepted, if_false, pack, ne_comm.mp h, successEq, decrement]

set_option linter.unusedSimpArgs false in
theorem fastEq (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    fastPath code n s d i r = some (pack s (fastSpec n s d i r)) := by
  rw [lifted]
  have k0 : r.k.toNat = 0 ↔ r.k = 0 := (BitVec.toNat_eq (x := r.k) (y := 0)).symm
  have k1 : r.k.toNat = 1 ↔ r.k = 1 := (BitVec.toNat_eq (x := r.k) (y := 1)).symm
  simp only [tree, k0, k1, combinedEq, flagsM, flagsP, fastSpec, DeltaLedger.code]
  by_cases m : r.k = 0
  · have notPay : r.k ≠ 1 := by rw [m]; decide
    simp only [if_neg notPay, if_pos m, maintainEq d r m]
    by_cases exactAmount : r.c ≤ r.s ∧ r.s - r.c = r.w
    · rw [if_pos exactAmount, if_pos exactAmount]
      by_cases zero : r.n = 0 <;> by_cases flags : maintenanceFlags r.f <;>
        simp only [zero, flags, and_true, and_false, if_true, if_false,
          acceptedEq, refuse, refusedEq, pack] <;> rfl
    · simp only [if_neg exactAmount, refuse, refusedEq, pack] <;> rfl
  · simp only [if_neg m, ne_eq, ite_not]
    by_cases paid : r.k = 1
    · simp only [if_pos paid]
      by_cases waived : r.w = 0
      · simp only [if_pos waived]
        by_cases exactAmount : r.s = r.c
        · rw [payEq d r m exactAmount]
          by_cases flags : paymentFlags r.f <;> by_cases zero : r.n = 0 <;>
            by_cases assessed : r.ac = r.n <;> by_cases fee : r.af = r.c <;>
            simp only [exactAmount, flags, zero, assessed, fee, not_true, not_false_eq_true,
              and_true, and_false, true_and, false_and, if_true, if_false, acceptedEq,
              refuse, refusedEq, pack] <;> rfl
        · simp only [exactAmount, false_and, if_false, refuse, refusedEq, pack] <;> rfl
      · simp only [if_neg waived]
        by_cases ok : r.c ≤ top - r.w ∧ r.c + r.w = r.s <;>
          simp only [ok, and_true, if_true, if_false, refuse, refusedEq, pack] <;> rfl
    · simp only [if_neg paid]
      by_cases ok : r.c ≤ top - r.w ∧ r.c + r.w = r.s <;>
        simp only [ok, and_true, if_true, if_false, refuse, refusedEq, pack] <;> rfl

#print axioms fastEq
end NiuePay.A64.Deferred
