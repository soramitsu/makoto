import HeapProvenance

/-! LP64 arithmetic for the guards in sail_heap.c. The arithmetic
lemmas apply also to temporaries. Connecting an extent to a register
requires a live entry in the checked table, including its identity.
Neither a pointer's provenance nor a guard's execution can be inferred
from a successful arithmetic check. -/
namespace NiuePay.HeapABI
open HeapSafety HeapLayout HeapAccess
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Size := BitVec 64
abbrev Signed := BitVec 32

/-- The arithmetic part of sail_heap_index on a non-GMP allocation. -/
def VectorGuard (size : Nat) (len width index : Size) : Prop :=
  0 < width ∧ len ≤ (~~~(0 : Size))/width ∧ (len*width).toNat = size ∧ index < len

instance (size : Nat) (len width index : Size) :
    Decidable (VectorGuard size len width index) := by unfold VectorGuard; infer_instance

variable {t : Table} {r : Region} {size base : Nat} {len width index offset : Size}

theorem exactProduct (checked : VectorGuard size len width index) :
    len.toNat * width.toNat = size ∧ 0 < width.toNat ∧ index.toNat < len.toNat := by
  obtain ⟨nz,limit,space,bound⟩ := checked
  rw [BitVec.lt_def,show (0 : Size).toNat = 0 by decide] at nz
  rw [BitVec.le_def,BitVec.toNat_udiv,BitVec.toNat_not,show (0 : Size).toNat = 0 by decide,
      Nat.sub_zero,Nat.le_div_iff_mul_le nz] at limit
  rw [BitVec.toNat_mul,Nat.mod_eq_of_lt (by omega)] at space
  exact ⟨space,nz,BitVec.lt_def.mp bound⟩

/-- No wrap in the actual word arithmetic for any byte of a slot. -/
theorem slot (checked : VectorGuard size len width index)
    (extent : base + size ≤ 2^64) (within : offset < width) :
    let a := base + index.toNat * width.toNat + offset.toNat
    (BitVec.ofNat 64 base + index * width + offset).toNat = a ∧
    base ≤ a ∧ a < base + size ∧ a < 2^64 := by
  obtain ⟨capacity,pos,bound⟩ := exactProduct checked
  have hi := Nat.mul_le_mul_right width.toNat bound
  rw [Nat.succ_mul] at hi
  rw [BitVec.lt_def] at within
  dsimp only
  refine ⟨?_,by omega,by omega,by omega⟩
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_mul]
  rw [Nat.mod_eq_of_lt (show base < 2^64 by omega),
      Nat.mod_eq_of_lt (show index.toNat * width.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show base + index.toNat * width.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]

theorem vector (ok : accept t = true) (mem : r ∈ regions t)
    (checked : VectorGuard r.size len width index) :
    let a := r.base + index.toNat * width.toNat
    redeem (regions t) r.owner r.id a width.toNat = some a := by
  obtain ⟨capacity,pos,bound⟩ := exactProduct checked
  obtain ⟨start,extent⟩ := reserved ok mem
  have hit := (indexed ok mem pos (Nat.le_of_eq (capacity.trans extent.symm)) bound).1
  rwa [start] at hit

/-- Signed GMP _mp_size and _mp_alloc, interpreted as in value().
The nonnegative capacity guard precedes the signed negation. -/
def GmpGuard (used capacity : Signed) : Prop :=
  (0 : Signed).sle capacity ∧ used.sle capacity ∧ (-capacity).sle used

instance (used capacity : Signed) : Decidable (GmpGuard used capacity) := by
  unfold GmpGuard; infer_instance

variable {used capacity : Signed}

theorem magnitude (checked : GmpGuard used capacity) :
    (-capacity).toInt = -capacity.toInt ∧
    used.toInt.natAbs ≤ capacity.toNat ∧ capacity.toNat < 2^31 := by
  obtain ⟨pos,up,lo⟩ := checked
  rw [BitVec.sle_iff_toInt_le] at pos up lo
  have min : (BitVec.intMin 32).toInt = -2147483648 := by decide
  have zero : (0 : Signed).toInt = 0 := by decide
  have safe : capacity ≠ BitVec.intMin 32 := by intro h; rw [h] at pos; omega
  have neg := BitVec.toInt_neg_of_ne_intMin safe
  rw [neg] at lo
  have range := capacity.isLt
  have cast := BitVec.toInt_eq_toNat_cond capacity
  split at cast <;> omega

theorem capacityBytes (checked : GmpGuard used capacity) :
    (BitVec.ofNat 64 capacity.toNat * (8 : Size)).toNat = capacity.toNat * 8 ∧
    capacity.toNat * 8 < 2^64 := by
  have cap := (magnitude checked).2.2
  have fits : capacity.toNat * 8 < 2^64 := by omega
  refine ⟨?_,fits⟩
  rw [BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show capacity.toNat < 2^64 by omega)]
  change capacity.toNat * 8 % 2^64 = _
  exact Nat.mod_eq_of_lt fits

theorem empty (checked : GmpGuard used capacity) (zero : capacity = 0) :
    used.toInt.natAbs = 0 := by
  have h := (magnitude checked).2.1
  rw [zero,show (0 : Signed).toNat = 0 by decide] at h
  omega

/-- The allocation length comparison uses _mp_alloc, not _mp_size.
A negative integer has the same limb access bound as its magnitude. -/
theorem limb (ok : accept t = true) (mem : r ∈ regions t) (kind : r.kind = 3)
    (checked : GmpGuard used capacity)
    (storage : (BitVec.ofNat 64 capacity.toNat * (8 : Size)).toNat = r.size)
    (index : Nat) (within : index < used.toInt.natAbs) :
    redeem (regions t) r.owner r.id (r.base + index*8) 8 = some (r.base + index*8) := by
  rw [(capacityBytes checked).1] at storage
  have limit := (magnitude checked).2.1
  obtain ⟨start,extent⟩ := reserved ok mem
  have hit := limbs ok mem kind used.toInt.natAbs (by omega) within
  rwa [start] at hit

theorem controls :
    VectorGuard 16 2 8 1 ∧ ¬VectorGuard 16 2 8 2 ∧
    ¬VectorGuard 0 1 0 0 ∧ ¬VectorGuard 8 0x2000000000000001 8 0 ∧
    GmpGuard (-2) 2 ∧ ¬GmpGuard (-3) 2 ∧ ¬GmpGuard 3 2 ∧
    ¬GmpGuard 0 (-1) ∧ ¬GmpGuard 0x80000000 0x7fffffff := by decide

#print axioms exactProduct
#print axioms slot
#print axioms vector
#print axioms magnitude
#print axioms capacityBytes
#print axioms empty
#print axioms limb
#print axioms controls
end NiuePay.HeapABI
