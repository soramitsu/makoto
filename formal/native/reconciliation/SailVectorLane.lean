import RetailDecode

/-! Integer and logical operations for the normal A64 SIMD projection.
Lanes are numbered from the least significant end. The lane setter
below writes a new vector from all its elements. It keeps no prior
bits beyond the selected data size. -/
namespace NiuePay.SailVector
open RetailDecode (mask cut field lanes)
set_option autoImplicit false
set_option maxHeartbeats 4000000

def slice (x pos width : Nat) := x / 2^pos % 2^width

def assemble (count width : Nat) (value : Nat → Nat) :=
  (List.range count).foldl (fun v j =>
    v ||| ((value j % 2^width) <<< (j*width))) 0

theorem low (x width : Nat) : x % 2^width = cut x width := by
  rw [cut,mask,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]

theorem elem (x pos width : Nat) : slice x pos width = field x pos width := by
  rw [slice,field,Nat.shiftRight_eq_div_pow,low]

theorem packed (count width : Nat) (value : Nat → Nat) :
    assemble count width value = lanes count width value := by
  simp only [assemble,lanes,low]

theorem written (count width : Nat) (value : Nat → Nat) (i : Nat) :
    (assemble count width value).testBit i =
      if i < count*width then (value (i/width)).testBit (i%width) else false := by
  induction count with
  | zero => simp [assemble]
  | succ n ih =>
    simp only [assemble,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.succ_mul]
    unfold assemble at ih
    rw [ih]
    by_cases old : i < n*width
    · rw [if_pos old,if_pos (by omega : i < n*width+width)]
      simp [Nat.not_le.mpr old]
    rw [if_neg old]
    by_cases here : i < n*width + width
    · have pos : 0 < width := by omega
      have q : i / width = n := by
        apply Nat.le_antisymm
        · apply Nat.le_of_lt_succ
          rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
          exact here
        · exact (Nat.le_div_iff_mul_le pos).mpr (by omega)
      have m : i%width = i-n*width := by
        have e := Nat.mod_add_div i width
        rw [q,Nat.mul_comm width n] at e
        omega
      simp [here,q,m,show n*width ≤ i by omega, show i-n*width < width by omega]
    · simp [here,show ¬i-n*width < width by omega]

def pairSum (x : Nat) := (slice x 0 64 + slice x 64 64) % 2^64

theorem pair (x : Nat) : pairSum x = cut (x + (x >>> 64)) 64 := by
  rw [pairSum,slice,slice,Nat.pow_zero,Nat.div_one,← Nat.add_mod,low,Nat.shiftRight_eq_div_pow]

def sumBytes (x n : Nat) := ((List.range n).map fun j => slice x (8*j) 8).sum

private theorem sumBound (x n : Nat) : sumBytes x n ≤ n*255 := by
  induction n with
  | zero => simp [sumBytes]
  | succ n ih =>
    have bound : slice x (8*n) 8 < 256 := Nat.mod_lt _ (by decide : 0 < 2^8)
    simp only [sumBytes,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil] at ih ⊢
    omega

theorem addLong (x : Nat) :
    sumBytes x 8 % 2^16 = ((List.range 8).map fun j => field x (8*j) 8).sum := by
  have small := sumBound x 8
  rw [Nat.mod_eq_of_lt (show sumBytes x 8 < 2^16 by omega)]
  simp only [sumBytes,elem]

def maxBytes (x n : Nat) :=
  (List.range n).foldl (fun v j => max v (slice x (8*j) 8)) 0

private theorem maxBound (x n : Nat) : maxBytes x n < 2^8 := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    simp only [maxBytes,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    have hit : slice x (8*n) 8 < 2^8 := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.max_def]
    split <;> assumption

theorem maximum (x n : Nat) :
    maxBytes x n % 2^8 = (List.range n).foldl (fun v j => max v (field x (8*j) 8)) 0 := by
  rw [Nat.mod_eq_of_lt (maxBound x n)]
  simp only [maxBytes,elem]

/-- The decoder's register file is Nat-valued. On a malformed Q input
the reference complement saturates at zero. Preserve that extension to
oversized inputs separately from the architectural operation. -/
def invert (x : Nat) :=
  if x < 2^128 then (~~~(BitVec.ofNat 128 x)).toNat else 0

theorem complement (x : Nat) : invert x = mask 128 - x := by
  unfold invert mask
  rw [Nat.one_shiftLeft]
  split
  · rename_i small
    rw [BitVec.toNat_not,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · omega

/-- Sail's VBSL uses the old destination as the selection mask and
computes the two XORs before the destination is overwritten. -/
def selectBits (x y z : Nat) :=
  if z < 2^128 then (y ^^^ ((y ^^^ x) &&& z)) % 2^128 else x &&& z

theorem selection (x y z : Nat) :
    selectBits x y z = (x &&& z) ||| (y &&& (mask 128 - z)) := by
  by_cases small : z < 2^128
  · have inv : mask 128 - z = mask 128 ^^^ z := by
      rw [← complement,invert,if_pos small,BitVec.not_def,BitVec.toNat_xor,
        BitVec.toNat_allOnes,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,mask,Nat.one_shiftLeft]
    rw [selectBits,if_pos small,inv]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,
      mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    by_cases bit : i < 128
    · simp only [bit,decide_true,Bool.true_and]
      cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> decide
    have zero : z.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [zero,bit]
  · have empty : mask 128 - z = 0 := by rw [mask,Nat.one_shiftLeft]; omega
    simp [selectBits,small,empty]

#print axioms low
#print axioms elem
#print axioms packed
#print axioms written
#print axioms pair
#print axioms addLong
#print axioms maximum
#print axioms complement
#print axioms selection
end NiuePay.SailVector
