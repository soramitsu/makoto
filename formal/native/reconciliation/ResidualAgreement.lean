import ResidualProof

/-! Relate the concrete three-way rejection tree and both publication
sequences to the independent Delta transition. No solver results are
imported here. -/
namespace NiuePay.A64.Residual
open NiuePay.Batch NiuePay.Batch.DeltaLedger
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option autoImplicit false

theorem carryEq (h l x : Word) : roomUpper h l x = h + bit x l := rfl

theorem flip (x y : Word) : bit x y = bit y x := by
  have c (a b : Word) : bit a b = if b.toNat + a.toNat < 2^64 then 0 else 1 := by
    have eq := roomUpper_eq 0 b a
    simp [carryEq, upper] at eq
    exact eq
  rw [c, c, Nat.add_comm]

theorem writeEq (s d : Totals) (i : Word) :
    written s d (d.m + (i - (d.p - s.p))) = publish s d i := by
  simp only [written, publish, merge, credit, scheduled, collected, waived, carryEq,
    flip d.wl d.cl]
  congr 1 <;> ac_rfl

theorem passEq (s d : Totals) (i : Word) :
    written s d (s.p + d.m + i - d.p) = publish s d i := by
  rw [← writeEq]
  congr 1
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

theorem refuseEq (s d : Totals) (i : Word) :
    written s d (s.p + d.m - d.p + i) = publish s d i := by
  rw [← writeEq]
  congr 1
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  ac_rfl

theorem creditEq (h l x : Word) : h + bit x l = upper h l x := roomUpper_eq h l x

theorem maintain (d : Totals) (r : Row) (h : r.k = 0) (z : r.n = 0) :
    creditWords d r 0 = advance d r := by
  simp [creditWords, advance, h, z, byte, credit, collected, waived, bit, roomUpper,
    BitVec.add_comm]

theorem pay (d : Totals) (r : Row) (h : r.k = 1) (z : r.w = 0) :
    creditWords d r r.c = advance d r := by
  have zero (w : Word) : bit (0#64) w = 0#64 := by simp [bit]
  simp [creditWords, advance, h, z, byte, payment, zero]
  simp [creditEq]

theorem balanced (r : Row) :
    (r.c ≤ r.s ∧ r.s - r.c = r.w) ↔
    (r.c.toNat + r.w.toNat < 2^64 ∧ r.w + r.c = r.s) := by
  constructor
  · rintro ⟨le, eq⟩
    rw [← BitVec.toNat_inj, BitVec.toNat_sub_of_le le] at eq
    have := BitVec.le_def.mp le
    have := r.s.isLt
    refine ⟨by omega, BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨fit, eq⟩
    rw [← BitVec.toNat_inj, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at eq
    have le : r.c ≤ r.s := BitVec.le_def.mpr (by omega)
    refine ⟨le, BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_sub_of_le le]
    omega

theorem verdict (r : Row) :
    code r =
      if r.c ≤ r.s ∧ r.s - r.c = r.w then
        if r.k = 0 then
          if maintenanceFlags r.f ∧ r.n = 0 then 0 else 2
        else if r.k = 1 then
          if paymentFlags r.f ∧ r.w = 0 ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c then 0 else 3
        else 6
      else 1 := by
  let empty : Totals := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩
  have room : Headroom empty (0+1) := by unfold Headroom; decide
  have nz : (0 : Word) ≠ top := by decide
  rw [status room]
  simp only [balanced]
  have full (x : Word) : fits 0 0 x := Or.inr nz
  simp only [step, empty, nz, if_false, full, and_self, if_true]
  repeat' split
  all_goals rfl

theorem byteNat (f : BitVec 8) : (byte f).toNat = f.toNat := by
  have := f.isLt
  rw [byte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem kindOne (r : Row) : byte r.k = 1 ↔ r.k = 1 := by
  rw [← BitVec.toNat_inj, byteNat, ← BitVec.toNat_inj (x := r.k)]
  rfl

theorem mask (f : BitVec 8) (m : Nat) :
    (flag f m).toNat = f.toNat % m := by
  have := f.isLt
  rw [flag, BitVec.toNat_ofNat, byteNat, Nat.mod_eq_of_lt (by have := Nat.mod_le f.toNat m; omega)]

theorem maintenanceMask (f : BitVec 8) :
    flag f 8 = 4 ↔ maintenanceFlags f := by
  rw [← BitVec.toNat_inj, mask]
  change f.toNat % 8 = 4 ↔ _
  unfold maintenanceFlags
  omega

theorem paymentMask (f : BitVec 8) :
    flag f 16 = 11 ↔ paymentFlags f := by
  rw [← BitVec.toNat_inj, mask]
  change f.toNat % 16 = 11 ↔ _
  unfold paymentFlags
  omega

theorem rejectedM (r : Row) (h : r.k = 0) :
    (rejected r).toNat % 2 = 1 ↔ ¬ (maintenanceFlags r.f ∧ r.n = 0) := by
  have other : r.k ≠ 1 := by simp [h]
  simp only [rejected, kindOne, other, if_false, maintenanceMask, beq_iff_eq]
  by_cases m : maintenanceFlags r.f <;> by_cases z : r.n = 0 <;> simp only [m, z, if_true, if_false] <;> decide

theorem rejectedP (r : Row) (h : r.k = 1) :
    (rejected r).toNat % 2 = 1 ↔
      ¬ (paymentFlags r.f ∧ r.w = 0 ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c) := by
  have k := (kindOne r).mpr h
  simp only [rejected, k, if_true, Bool.and_eq_true, paymentMask, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq]
  by_cases a : r.ac = r.n ∧ r.af = r.c
  · rw [if_pos a]
    by_cases z : r.n = 0
    · simp [z]
    · rw [if_pos z]
      by_cases b : paymentFlags r.f ∧ r.w = 0
      · rw [if_pos b]
        simp only [a, z, ne_eq, b.1, b.2]
        decide
      · rw [if_neg b]
        exact iff_of_true (by decide) (fun x => b ⟨x.1, x.2.1⟩)
  · simp [a]

theorem conserveTest (r : Row) :
    (((if r.c ≤ r.s then (1 : Word) else 0) == 1 && r.s - r.c == r.w) = true) ↔
      r.c ≤ r.s ∧ r.s - r.c = r.w := by
  by_cases h : r.c ≤ r.s <;> simp [h]

theorem highTest (r : Row) :
    (((if 1 ≤ byte r.k then (1 : Word) else 0) == 1 && !(byte r.k == 1)) = true) ↔
      (r.k ≠ 0 ∧ r.k ≠ 1) := by
  have pos : 1 ≤ byte r.k ↔ r.k ≠ 0 := by
    rw [BitVec.le_def, byteNat, ne_eq, ← BitVec.toNat_inj]
    change 1 ≤ r.k.toNat ↔ ¬ r.k.toNat = 0
    omega
  by_cases h : 1 ≤ byte r.k
  · simp only [if_pos h, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq, ne_eq, kindOne, pos.mp h, not_false_eq_true, true_and]
  · have z := mt pos.mpr h
    simp only [if_neg h, Bool.and_eq_true, beq_iff_eq, z, false_and, show (0 : Word) ≠ 1 by decide]

theorem nextWords (n : Lengths) (s d : Totals) (r : Row) (v : Word) :
    let a := creditWords d r v
    written s a (s.p + d.m + n.kind - a.p) = publish s a n.kind :=
  passEq s (creditWords d r v) n.kind

/-- The entire mixed scalar cut, including both terminal publications,
agrees with the local equation for every index and arbitrary live totals. -/
theorem mixedRow (n : Lengths) (s d : Totals) (i : Word) (r : Row) :
    run n s d i r = some (Adaptive.tag true (Deferred.fastSpec n s d i r)) := by
  rw [lifted]
  simp only [tree, refuseEq, nextWords, conserveTest, highTest, beq_iff_eq, kindOne,
    Deferred.fastSpec, verdict, eq_comm (a := n.kind) (b := i + 1)]
  by_cases good : r.c ≤ r.s ∧ r.s - r.c = r.w
  · rw [if_pos good, if_pos good]
    by_cases m : r.k = 0
    · simp only [m, show (0 : BitVec 8) ≠ 1 by decide, rejectedM r m, if_true, if_false, ne_eq, not_true_eq_false,
        false_and, ite_not]
      by_cases ok : maintenanceFlags r.f ∧ r.n = 0
      · simp only [if_pos ok, maintain d r m ok.2, if_true]
        split <;> rfl
      · rw [if_neg ok, if_neg ok]; rfl
    · by_cases p : r.k = 1
      · simp only [p, rejectedP r p, if_true, if_false, ne_eq, not_true_eq_false,
          and_false, ite_not]
        by_cases ok : paymentFlags r.f ∧ r.w = 0 ∧ r.n ≠ 0 ∧ r.ac = r.n ∧ r.af = r.c
        · simp only [if_pos ok, pay d r p ok.2.1]
          split <;> rfl
        · rw [if_neg ok, if_neg ok]; rfl
      · simp only [if_pos (And.intro m p), if_neg m, if_neg p]
        rfl
  · rw [if_neg good, if_neg good]; rfl

#print axioms mixedRow

end NiuePay.A64.Residual
