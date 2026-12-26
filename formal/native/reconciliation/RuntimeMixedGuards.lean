import RuntimeMixedProof

/- What the theorems leave out. Each hypothesis that excludes a use of a helper has an
   example here where the use gives a different answer. The driver looks for such uses
   among the generated calls. -/
namespace NiuePay.RuntimeMixed
set_option autoImplicit false

/-- Cell 0 is sail_lib_tmp1, 1 to 5 are the given values. -/
def bank (a b c d e : Int) : Heap := fun p =>
  match p with | 1 => a | 2 => b | 3 => c | 4 => d | 5 => e | _ => 0

/-! ## The hypotheses can be met -/

theorem inhabited (w : Nat) (fit : w < 2^64) (v : BitVec w) (d : Nat) :
    Holds (put (fun _ => 0) d (v.toNat : Int)) ⟨BitVec.ofNat 64 w,d⟩ v :=
  ⟨by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt fit,put_same _ _ _⟩

/-! ## Results in place, as in the generated calls -/

theorem add_in_place (h : Heap) (tmp : Nat) (a b : LBits) (w : Nat) (x y : BitVec w)
    (hx : Holds h a x) (hy : Holds h b y) (apart : a.bits ≠ tmp) :
    Gives h a.bits [a.bits,tmp] (some (addBits h a.bits tmp a b)) (x + y) :=
  add_bits h a.bits tmp a b w x y hx hy apart

theorem xor_in_place (h : Heap) (a b : LBits) (w : Nat) (x y : BitVec w)
    (hx : Holds h a x) (hy : Holds h b y) : Gives h a.bits [a.bits] (xorBits h a.bits a b) (x ^^^ y) :=
  xor_bits h a.bits a b w x y hx hy

theorem not_in_place (h : Heap) (a : LBits) (w : Nat) (v : BitVec w) (x : Holds h a v) :
    Gives h a.bits [a.bits] (notBits h a.bits a) (~~~v) := not_bits h a.bits a w v x

theorem update_in_place (h : Heap) (a : LBits) (n : Nat) (bit : U64) (w i : Nat) (v : BitVec w) (b : Bool)
    (x : Holds h a v) (index : h n = (i : Int)) (lt : i < w) (norm : bit = (BitVec.ofBool b).setWidth 64) :
    Gives h a.bits [a.bits] (some (updateLbits h a.bits a n bit)) (updated v i b) :=
  update_lbits h a.bits a n bit w i v b x index lt norm

theorem set_slice_in_place (h : Heap) (a : LBits) (s : Nat) (part : LBits) (w n start : Nat)
    (v : BitVec w) (y : BitVec n) (x : Holds h a v) (hy : Holds h part y) (hs : h s = (start : Int))
    (inside : start + n ≤ w) (distinct : part.bits ≠ a.bits) :
    Gives h a.bits [a.bits] (setSlice h a.bits a s part) (inserted v start y) :=
  set_slice h a.bits a s part w n start v y x hy hs inside distinct

theorem update_subrange_in_place (h : Heap) (a : LBits) (nCell mCell : Nat) (part : LBits)
    (w n m : Nat) (v : BitVec w) (y : BitVec (n-m+1)) (x : Holds h a v) (hy : Holds h part y)
    (hn : h nCell = (n : Int)) (hm : h mCell = (m : Int)) (order : m ≤ n) (inside : n < w)
    (distinct : part.bits ≠ a.bits) :
    Gives h a.bits [a.bits] (updateSubrange h a.bits a nCell mCell part) (inserted v m y) :=
  vector_update_subrange_lbits h a.bits a nCell mCell part w n m v y x hy hn hm order inside distinct

/-! ## Uses that give a different answer -/

abbrev value (o : Option Out) (p : Nat) : Option (Nat × Int) := o.map fun x => (x.len.toNat,x.heap p)

/-- append over its second operand: 1 ++ 1 becomes 2. Over the first it is 3. -/
theorem append_over_second :
    value (some (append (bank 1 1 0 0 0) 2 ⟨1,1⟩ ⟨1,2⟩)) 2 = some (2,2) ∧
    value (some (append (bank 1 1 0 0 0) 1 ⟨1,1⟩ ⟨1,2⟩)) 1 = some (2,3) ∧
    ((1#1) ++ (1#1)).toNat = 3 := by decide

/-- append_64 into another descriptor takes its length from that descriptor: 72 and not 80. -/
theorem append_64_other :
    value (some (append64 (bank 0 5 0 0 0) ⟨8,1⟩ ⟨16,2⟩ 7)) 1 = some (72,5*2^64+7) := by decide

/-- slice over its operand clears it before reading: 0 and not 3. -/
theorem slice_over_operand :
    value (slice (bank 7 0 0 1 2) 1 ⟨3,1⟩ 4 5) 1 = some (2,0) ∧
    value (slice (bank 7 0 0 1 2) 2 ⟨3,1⟩ 4 5) 2 = some (2,3) := by decide

/-- set_slice over the inserted part: 0 and not 2. -/
theorem set_slice_over_part :
    value (setSlice (bank 0 1 0 1 0) 2 ⟨2,1⟩ 4 ⟨1,2⟩) 2 = some (2,0) ∧
    value (setSlice (bank 0 1 0 1 0) 3 ⟨2,1⟩ 4 ⟨1,2⟩) 3 = some (2,2) := by decide

theorem update_subrange_over_part :
    value (updateSubrange (bank 0 1 0 1 1) 2 ⟨2,1⟩ 4 5 ⟨1,2⟩) 2 = some (2,0) ∧
    value (updateSubrange (bank 0 1 0 1 1) 3 ⟨2,1⟩ 4 5 ⟨1,2⟩) 3 = some (2,2) := by decide

/-- The scratch cell of normalize_lbits. It is static in sail.c, so no descriptor holds it. -/
theorem result_in_scratch :
    value (some (addBits (bank 1 1 0 0 0) 0 0 ⟨2,1⟩ ⟨2,2⟩)) 0 = some (2,3) ∧
    ((1#2) + (1#2)).toNat = 2 := by decide

/-- mpz_get_ui drops the sign and the high bits. -/
theorem get_ui_outside :
    sailIntGetUi (bank (-1) 0 0 0 0) 1 = 1 ∧ sailIntGetUi (bank (2^64) 0 0 0 0) 1 = 0 := by decide

/-- CREATE_OF(mach_int, sail_int) is mpz_get_ui, so it returns 1 for -1. CONVERT_OF gives -1. -/
theorem create_mach_int_negative :
    machOfIntCreate (bank (-1) 0 0 0 0) 1 = 1 ∧
    machOfInt (bank (-1) 0 0 0 0) 1 = some (BitVec.ofInt 64 (-1)) := by decide

/-- A shift amount outside the 64-bit range is taken modulo 2^64 of its absolute value. -/
theorem shift_outside :
    value (some (shiftl (bank 1 0 0 (2^64) 0) 2 0 ⟨4,1⟩ 4)) 2 = some (4,1) ∧
    value (some (shiftl (bank 1 0 0 (-1) 0) 2 0 ⟨4,1⟩ 4)) 2 = some (4,2) ∧
    value (some (shiftr (bank 8 0 0 (2^64) 0) 2 ⟨4,1⟩ 4)) 2 = some (4,8) := by decide

theorem shift_expected (v : BitVec 4) : v <<< (2^64 : Nat) = 0#4 ∧ v >>> (2^64 : Nat) = 0#4 :=
  ⟨BitVec.shiftLeft_eq_zero (by decide),BitVec.ushiftRight_eq_zero (by decide)⟩

/-- update_lbits treats every nonzero bit operand as one. update_fbits reads its lowest bit. -/
theorem update_even :
    value (some (updateLbits (bank 0 0 0 0 0) 2 ⟨4,1⟩ 4 2)) 2 = some (4,1) := by decide

/-- update_lbits does not check the index, and bit 4 of a 4-bit result is not canonical. -/
theorem update_outside :
    value (some (updateLbits (bank 0 0 0 4 0) 2 ⟨4,1⟩ 4 1)) 2 = some (4,16) := by decide

/-- From 65 bits on, the mask of the conversion from fbits is zero. -/
theorem long_fbits : value (some (lbitsOfFbits (bank 0 0 0 0 0) 1 1 65)) 1 = some (65,0) := by decide

/-- Lengths that disagree stop at an assert, except in add_bits. -/
theorem lengths :
    (subBits (bank 1 1 0 0 0) 3 0 ⟨2,1⟩ ⟨3,2⟩).isNone ∧ (andBits (bank 1 1 0 0 0) 3 ⟨2,1⟩ ⟨3,2⟩).isNone ∧
    value (some (addBits (bank 1 4 0 0 0) 3 0 ⟨2,1⟩ ⟨3,2⟩)) 3 = some (2,1) := by decide

#print axioms inhabited
#print axioms add_in_place
#print axioms xor_in_place
#print axioms not_in_place
#print axioms update_in_place
#print axioms set_slice_in_place
#print axioms update_subrange_in_place
#print axioms append_over_second
#print axioms append_64_other
#print axioms slice_over_operand
#print axioms set_slice_over_part
#print axioms update_subrange_over_part
#print axioms result_in_scratch
#print axioms get_ui_outside
#print axioms create_mach_int_negative
#print axioms shift_outside
#print axioms shift_expected
#print axioms update_even
#print axioms update_outside
#print axioms long_fbits
#print axioms lengths
end NiuePay.RuntimeMixed
