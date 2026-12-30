import Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Norito.Release.HeaderWriter

/-- Apply the signed one-byte store once per counted-loop iteration, in program order. -/
def writeLoop (lo : Nat) : Nat → Nat → Nat → (Nat → BitVec 8) → BitVec 8 → BitVec 8
  | 0,_,_,_,old => old
  | n+1, off, j, rhs, old =>
    if j = off + (lo+n) then rhs (lo+n) else writeLoop lo n off j rhs old

theorem loop_effect (lo n off j : Nat) (rhs : Nat → BitVec 8) (old : BitVec 8) :
    writeLoop lo n off j rhs old = (if off+lo ≤ j ∧ j < off+lo+n then rhs (j-off) else old) := by
  induction n with
  | zero => rw [if_neg (by omega)]; rfl
  | succ n ih =>
    rw [writeLoop,ih]
    by_cases last : j = off+(lo+n)
    · rw [if_pos last, if_pos (by omega),show j-off = lo+n by omega]
    · rw [if_neg last]; by_cases prev : off+lo ≤ j ∧ j < off+lo+n
      · rw [if_pos prev,if_pos (by omega)]
      · rw [if_neg prev,if_neg (by omega)]

CORE_BODY

def wire (layout start : Nat) (size : BitVec 64) (s : Nat → BitVec 8) (j : Nat) (old : BitVec 8) :=
  if 40 ≤ j ∧ j < start then 0 else
  if j=39 then (if layout=1 then 2 else 0) else
  if 23 ≤ j ∧ j < 31 then (size >>> ((j-23)*8)).setWidth 8 else
  if j=22 then 0 else if 6 ≤ j ∧ j < 22 then s (j-6) else
  if j=5 then (if layout=2 then 1 else 0) else
  if j=4 then 0 else if j=3 then 48 else if j=2 then 84 else
  if j=1 then 82 else if j=0 then 78 else old

theorem source_effect (l start : Nat) (size : BitVec 64) (s : Nat → BitVec 8) (j : Nat) (old : BitVec 8)
    (admitted : 40 ≤ start) : coreByte l start size s j old = wire l start size s j old := by
  simp only [coreByte,loop_effect,wire, Nat.reduceSub,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,Nat.sub_zero]
  rw [show 40+(start-40) = start by omega]

/-- Every read/write in the three counted loops is within its signed slice loan. -/
theorem bounds (start cap : Nat) (ok : 40 ≤ start ∧ start ≤ cap) :
    (∀ j < 16, 6+j < cap ∧ j < 16) ∧ (∀ j < 8, 23+j < cap ∧ 8*j < 64) ∧
    (∀ j < start-40, 40+j < cap) ∧ 39 < cap := by grind

theorem retainedChecksumAndSuffix (l start : Nat) (size : BitVec 64) (s : Nat → BitVec 8)
    (j : Nat) (old : BitVec 8) (ok : 40 ≤ start) (kept : (31 ≤ j ∧ j < 39) ∨ start ≤ j) :
    coreByte l start size s j old = old := by
  rw [source_effect _ _ _ _ _ _ ok]; unfold wire; repeat' split <;> grind

/-- Fixed-width bitvector spelling used by the native symbolic executor. -/
def specByte (layout start size : BitVec 64) (schema : BitVec 128) (j : BitVec 64) (old : BitVec 8) :=
  if (40 : BitVec 64) ≤ j ∧ j < start then 0 else
  if j=39 then (if layout=1 then 2 else 0) else
  if (23 : BitVec 64) ≤ j ∧ j < 31 then (size >>> ((j-23)*8)).setWidth 8 else
  if j=22 then 0 else if (6 : BitVec 64) ≤ j ∧ j < 22 then (schema >>> ((j-6).setWidth 128 * 8)).setWidth 8 else
  if j=5 then (if layout=2 then 1 else 0) else
  if j=4 then 0 else if j=3 then 48 else if j=2 then 84 else
  if j=1 then 82 else if j=0 then 78 else old

def atSchema (schema : BitVec 128) (i : Nat) := (schema >>> (i*8)).setWidth 8

theorem spec_source (l start size j : BitVec 64) (schema : BitVec 128) (old : BitVec 8) (ok : 40 ≤ start.toNat) :
    specByte l start size schema j old = coreByte l.toNat start.toNat size (atSchema schema) j.toNat old := by
  rw [source_effect _ _ _ _ _ _ ok]; unfold specByte wire atSchema
  have eql (a : BitVec 64) (n : Nat) (fit : n < 2^64) : a = BitVec.ofNat 64 n ↔ a.toNat = n := by
    constructor
    · rintro rfl; simp [Nat.mod_eq_of_lt fit]
    · intro h; rw [← h]; simp
  have size_at (h : 23 ≤ j.toNat ∧ j.toNat < 31) :
      ((j-23)*8).toNat = (j.toNat-23)*8 := by
    have lo : (23 : BitVec 64) ≤ j := h.1
    rw [BitVec.toNat_mul,BitVec.toNat_sub_of_le lo]; change ((j.toNat-23)*8) % 18446744073709551616 = _; omega
  have schema_at (h : 6 ≤ j.toNat ∧ j.toNat < 22) :
      ((j-6).setWidth 128 * 8).toNat = (j.toNat-6)*8 := by
    have lo : (6 : BitVec 64) ≤ j := h.1
    rw [BitVec.toNat_mul,BitVec.toNat_setWidth,BitVec.toNat_sub_of_le lo]
    change ((((j.toNat-6) % 2^128)*8) % 2^128) = _; omega
  simp only [BitVec.le_def,BitVec.lt_def,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod]
  have n40 : (40 : BitVec 64).toNat = 40 := rfl
  have n23 : (23 : BitVec 64).toNat = 23 := rfl
  have n31 : (31 : BitVec 64).toNat = 31 := rfl
  have n6 : (6 : BitVec 64).toNat = 6 := rfl
  have n22 : (22 : BitVec 64).toNat = 22 := rfl
  simp only [n40,n23,n31,n6,n22]
  have hl1 : l=1 ↔ l.toNat=1 := eql l 1 (by decide)
  have hl2 : l=2 ↔ l.toNat=2 := eql l 2 (by decide)
  have h0 : j=0 ↔ j.toNat=0 := eql j 0 (by decide)
  have h1 : j=1 ↔ j.toNat=1 := eql j 1 (by decide)
  have h2 : j=2 ↔ j.toNat=2 := eql j 2 (by decide)
  have h3 : j=3 ↔ j.toNat=3 := eql j 3 (by decide)
  have h4 : j=4 ↔ j.toNat=4 := eql j 4 (by decide)
  have h5 : j=5 ↔ j.toNat=5 := eql j 5 (by decide)
  have h22 : j=22 ↔ j.toNat=22 := eql j 22 (by decide)
  have h39 : j=39 ↔ j.toNat=39 := eql j 39 (by decide)
  simp only [hl1,hl2,h0,h1,h2,h3,h4,h5,h22,h39]
  by_cases sz : 23 ≤ j.toNat ∧ j.toNat < 31 <;> by_cases sc : 6 ≤ j.toNat ∧ j.toNat < 22 <;>
    simp only [sz,sc,true_and,false_and,and_true,and_false,if_true,if_false] <;> try rfl
  all_goals try (exfalso; omega)
  all_goals first | rw [BitVec.ushiftRight_eq', size_at sz] | rw [BitVec.ushiftRight_eq', schema_at sc]
end Norito.Release.HeaderWriter
