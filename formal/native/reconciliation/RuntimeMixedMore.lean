import RuntimeMixedGuards

/- The remaining bitvector helpers that the generated model calls, in the setting of
   RuntimeMixedModel: a trusted reading of the quoted C, over the same GMP definitions. -/
namespace NiuePay.RuntimeMixedMore
open NiuePay.RuntimeMixed
set_option autoImplicit false

/-! ## Definitions -/

/- C neq_bits
  assert(op1.len == op2.len);
  for (mp_bitcnt_t i = 0; i < op1.len; i++) {
    if (mpz_tstbit(*op1.bits, i) != mpz_tstbit(*op2.bits, i)) return true;
  }
  return false;
-/
def neqLoop (x y : Int) (bound : U64) : Nat → U64 → Option Bool
  | 0,_ => none
  | k+1,i =>
    if i < bound then
      if tstbit x i.toNat ≠ tstbit y i.toNat then some true else neqLoop x y bound k (i+1)
    else some false
def neqBits (h : Heap) (a b : LBits) : Option Bool :=
  if a.len = b.len then neqLoop (h a.bits) (h b.bits) a.len (a.len.toNat+1) 0 else none

/- C UNDEFINED(lbits)
  zeros(rop, len);
-/
def undefinedLbits (h : Heap) (r n : Nat) : Out := zeros h r n

/- C arith_shiftr
  rop->len = op1.len;
  mp_bitcnt_t shift_amt = mpz_get_ui(op2);
  if (shift_amt > op1.len) shift_amt = op1.len;
  mpz_fdiv_q_2exp(*rop->bits, *op1.bits, shift_amt);
  if (op1.len > 0 && mpz_tstbit(*op1.bits, op1.len - 1) != 0) {
    for (; shift_amt > 0; shift_amt--) {
      mpz_setbit(*rop->bits, op1.len - shift_amt);
    }
  }
-/
def fill (r : Nat) (len : U64) : Nat → U64 → Heap → Option Heap
  | 0,_,_ => none
  | k+1,s,h => if 0 < s then fill r len k (s-1) (put h r (setbit (h r) (len - s))) else some h
def arithShiftr (h : Heap) (r : Nat) (op : LBits) (n : Nat) : Option Out :=
  let s := getUi (h n)
  let s := if op.len < s then op.len else s
  let h := put h r (fdiv2exp (h op.bits) s)
  if 0 < op.len ∧ tstbit (h op.bits) (op.len-1).toNat = true then
    (fill r op.len (s.toNat+1) s h).map (⟨·,op.len⟩)
  else some ⟨h,op.len⟩

/- C replicate_bits
  uint64_t op2_ui = mpz_get_ui(op2);
  rop->len = op1.len * op2_ui;
  mpz_set_ui(*rop->bits, 0);
  for (int i = 0; i < op2_ui; i++) {
    mpz_mul_2exp(*rop->bits, *rop->bits, op1.len);
    mpz_ior(*rop->bits, *rop->bits, *op1.bits);
  }
-/
/-- The counter is a signed int. Its increment past 2^31-1 is undefined, so it gives none. -/
def replicateLoop (r src : Nat) (len count : U64) : Nat → Nat → Heap → Option Heap
  | 0,_,_ => none
  | k+1,i,h =>
    if i < count.toNat then
      let h := put h r (mul2exp (h r) len)
      let h := put h r (lor (h r) (h src))
      if i+1 < 2^31 then replicateLoop r src len count k (i+1) h else none
    else some h
def replicateBits (h : Heap) (r : Nat) (op : LBits) (n : Nat) : Option Out :=
  let count := getUi (h n)
  (replicateLoop r op.bits op.len count (count.toNat+1) 0 (put h r (setUi 0))).map (⟨·,op.len * count⟩)

/- C get_slice_int
  uint64_t start = mpz_get_ui(start_mpz);
  uint64_t len = mpz_get_ui(len_mpz);

  mpz_set_ui(*rop->bits, 0ul);
  rop->len = len;

  for (uint64_t i = 0; i < len; i++) {
    if (mpz_tstbit(n, i + start)) mpz_setbit(*rop->bits, i);
  }
-/
def getSliceInt (h : Heap) (r l n s : Nat) : Option Out :=
  let start := getUi (h s)
  let len := getUi (h l)
  (up len (fun i g => if tstbit (g n) (i+start).toNat then put g r (setbit (g r) i) else g)
    (len.toNat+1) 0 (put h r (setUi 0))).map (⟨·,len⟩)

/- C set_slice_int
  uint64_t start = mpz_get_ui(start_mpz);

  mpz_set(*rop, n);

  for (uint64_t i = 0; i < slice.len; i++) {
    if (mpz_tstbit(*slice.bits, i)) {
      mpz_setbit(*rop, i + start);
    } else {
      mpz_clrbit(*rop, i + start);
    }
  }
-/
def setSliceInt (h : Heap) (r n s : Nat) (part : LBits) : Option Heap :=
  let start := getUi (h s)
  up part.len (move r part.bits start) (part.len.toNat+1) 0 (put h r (h n))

/-! ## Comparison and undefined values -/

theorem neq_loop (x y : Int) (bound : U64) (k : Nat) (i : U64) :
    neqLoop x y bound k i = (eqLoop x y bound k i).map (!·) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold neqLoop eqLoop
    by_cases lt : i < bound
    · by_cases ne : tstbit x i.toNat ≠ tstbit y i.toNat
      · simp only [if_pos lt,if_pos ne]; rfl
      · simp only [if_pos lt,if_neg ne]; exact ih (i+1)
    · simp only [if_neg lt]; rfl

theorem neq_bits (h : Heap) (a b : LBits) (w : Nat) (x y : BitVec w)
    (hx : Holds h a x) (hy : Holds h b y) : neqBits h a b = some (decide (x ≠ y)) := by
  have same : neqBits h a b = (eqBits h a b).map (!·) := by
    unfold neqBits eqBits
    by_cases len : a.len = b.len
    · simp only [if_pos len]; exact neq_loop _ _ _ _ _
    · simp only [if_neg len]; rfl
  rw [same,eq_bits h a b w x y hx hy]
  simp

/-- An undefined vector is zero, which is one of the values that Sail allows. -/
theorem undefined_lbits (h : Heap) (r n w : Nat) (len : h n = (w : Int)) (fit : w < 2^64) :
    Gives h r [r] (some (undefinedLbits h r n)) (0#w) := zeros_lbits h r n w len fit

/-! ## Arithmetic shift -/

theorem fill_ends (r : Nat) (len : U64) (s : Nat) (h : Heap) (le : s ≤ len.toNat) :
    ∃ g, fill r len (s+1) (BitVec.ofNat 64 s) h = some g ∧
      (∀ j, tstbit (g r) j = (tstbit (h r) j || decide (len.toNat - s ≤ j ∧ j < len.toNat))) ∧
      ∀ p, p ≠ r → g p = h p := by
  have small := len.isLt
  induction s generalizing h with
  | zero =>
    refine ⟨h,by simp [fill],fun j => ?_,fun _ _ => rfl⟩
    rw [decide_eq_false (by omega),Bool.or_false]
  | succ s ih =>
    have pos : (0 : U64) < BitVec.ofNat 64 (s+1) := by
      rw [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; simp
    have next : BitVec.ofNat 64 (s+1) - 1 = BitVec.ofNat 64 s := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      change (2^64 - 1 + (s+1) % 2^64) % 2^64 = s % 2^64
      omega
    have place : (len - BitVec.ofNat 64 (s+1)).toNat = len.toNat - (s+1) := by
      rw [BitVec.toNat_sub,BitVec.toNat_ofNat]; omega
    obtain ⟨g,run,bits,frame⟩ := ih (put h r (setbit (h r) (len - BitVec.ofNat 64 (s+1)))) (by omega)
    refine ⟨g,by rw [fill,if_pos pos,next,run],fun j => ?_,fun p ne => (frame p ne).trans (put_other _ _ _ _ ne)⟩
    rw [bits,put_same,tstbit_setbit,place]
    by_cases eq : j = len.toNat - (s+1)
    · rw [decide_eq_true (by omega : len.toNat - (s+1) ≤ j ∧ j < len.toNat)]
      simp [eq]
    · by_cases inside : len.toNat - s ≤ j ∧ j < len.toNat
      · rw [decide_eq_true inside,decide_eq_true (by omega : len.toNat - (s+1) ≤ j ∧ j < len.toNat)]
        simp
      · rw [decide_eq_false inside,decide_eq_false (by omega : ¬(len.toNat - (s+1) ≤ j ∧ j < len.toNat))]
        simp [Ne.symm eq]

theorem arith_shiftr (h : Heap) (r : Nat) (op : LBits) (n : Nat) (w s : Nat) (v : BitVec w)
    (x : Holds h op v) (amount : h n = (s : Int)) (fit : s < 2^64) (distinct : op.bits ≠ r) :
    Gives h r [r] (arithShiftr h r op n) (v.sshiftRight s) := by
  have wide := x.fits
  have vs : (getUi (h n)).toNat = s := by rw [amount,getUi_small s fit]
  have cut : (if op.len < getUi (h n) then op.len else getUi (h n)).toNat = min s w := by
    by_cases lt : op.len < getUi (h n)
    · rw [if_pos lt,x.len]
      rw [BitVec.lt_def,vs,x.len] at lt
      omega
    · rw [if_neg lt,vs]
      rw [BitVec.lt_def,vs,x.len] at lt
      omega
  unfold arithShiftr
  simp only
  generalize (if op.len < getUi (h n) then op.len else getUi (h n)) = t at cut ⊢
  have low (j : Nat) : tstbit (fdiv2exp (h op.bits) t) j = v.getLsbD (min s w + j) := by
    rw [x.val,fdiv2exp,Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),← Int.natCast_ediv,tstbit_nat,
      ← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,cut]
    rfl
  have sign : tstbit (put h r (fdiv2exp (h op.bits) t) op.bits) (op.len-1).toNat = v.getLsbD (op.len-1).toNat := by
    rw [put_other _ _ _ _ distinct,x.bit]
  have msb (pos : 0 < w) : v.getLsbD (op.len-1).toNat = v.msb := by
    have at_ : (op.len-1).toNat = w-1 := by
      rw [BitVec.toNat_sub,x.len]
      change (2^64 - 1 + w) % 2^64 = w-1
      omega
    rw [at_,BitVec.msb_eq_getLsbD_last]
  rw [sign]
  by_cases set : 0 < op.len ∧ v.getLsbD (op.len-1).toNat = true
  · rw [if_pos set]
    have pos : 0 < w := by have := set.1; rw [BitVec.lt_def,x.len] at this; exact this
    have one : v.msb = true := by rw [← msb pos]; exact set.2
    obtain ⟨g,run,bits,frame⟩ := fill_ends r op.len t.toNat (put h r (fdiv2exp (h op.bits) t)) (by rw [cut,x.len]; omega)
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at run
    rw [run]
    refine ⟨_,rfl,⟨x.len,value_of_bits _ fun j => ?_⟩,fun p out => ?_⟩
    · simp only
      rw [bits,put_same,low,BitVec.getLsbD_sshiftRight,cut,x.len,one]
      by_cases inside : j < w
      · by_cases near : s + j < w
        · rw [show min s w = s by omega,decide_eq_false (by omega : ¬(w - s ≤ j ∧ j < w)),if_pos near]
          simp [inside]
        · rw [decide_eq_true (by omega : w - min s w ≤ j ∧ j < w),if_neg near]
          simp [inside]
      · rw [BitVec.getLsbD_of_ge v _ (by omega),decide_eq_false (by omega : ¬(w - min s w ≤ j ∧ j < w)),
          decide_eq_true (by omega : w ≤ j)]
        rfl
    · simp at out
      exact (frame p out).trans (put_other _ _ _ _ out)
  · rw [if_neg set]
    refine ⟨_,rfl,⟨x.len,value_of_bits _ fun j => ?_⟩,fun p out => by simp at out; simp [put,out]⟩
    simp only
    rw [put_same,low,BitVec.getLsbD_sshiftRight]
    by_cases inside : j < w
    · have zero : v.msb = false := by
        rw [← msb (by omega)]
        cases b : v.getLsbD (op.len-1).toNat
        · rfl
        · exact absurd ⟨by rw [BitVec.lt_def,x.len]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) inside,b⟩ set
      by_cases near : s + j < w
      · rw [show min s w = s by omega,if_pos near]; simp [inside]
      · rw [if_neg near,zero,BitVec.getLsbD_of_ge v _ (by omega)]; simp
    · rw [BitVec.getLsbD_of_ge v _ (by omega),decide_eq_true (by omega : w ≤ j)]; rfl

/-! ## Replication -/

theorem replicate_steps (r src : Nat) (len count : U64) (w : Nat) (v : BitVec w) (width : len.toNat = w)
    (small : count.toNat < 2^31) (distinct : src ≠ r) (left i m : Nat) (h : Heap)
    (total : i + left = count.toNat) (part : h src = (v.toNat : Int)) (value : h r = (m : Int))
    (sofar : ∀ j, m.testBit j = (decide (j < w*i) && v.getLsbD (j % w))) :
    ∃ g, replicateLoop r src len count (left+1) i h = some g ∧
      (∀ j, tstbit (g r) j = (decide (j < w*count.toNat) && v.getLsbD (j % w))) ∧
      ∀ p, p ≠ r → g p = h p := by
  induction left generalizing i m h with
  | zero =>
    refine ⟨h,by rw [replicateLoop,if_neg (by omega)],fun j => ?_,fun _ _ => rfl⟩
    rw [value,tstbit_nat,sofar,show i = count.toNat by omega]
  | succ left ih =>
    rw [replicateLoop,if_pos (by omega)]
    simp only
    rw [if_pos (by omega)]
    have now : lor (put h r (mul2exp (h r) len) r) (put h r (mul2exp (h r) len) src) =
        ((m <<< w ||| v.toNat : Nat) : Int) := by
      rw [put_same,put_other _ _ _ _ distinct,part,value,mul2exp,width,← Int.natCast_mul,← Nat.shiftLeft_eq]
      rfl
    rw [now]
    obtain ⟨g,run,bits,frame⟩ := ih (i+1) (m <<< w ||| v.toNat)
      (put (put h r (mul2exp (h r) len)) r ((m <<< w ||| v.toNat : Nat) : Int)) (by omega)
      (by rw [put_other _ _ _ _ distinct,put_other _ _ _ _ distinct,part]) (put_same _ _ _) (fun j => by
        rw [Nat.testBit_or,Nat.testBit_shiftLeft,sofar]
        change (decide (j ≥ w) && (decide (j-w < w*i) && v.getLsbD ((j-w) % w)) || v.getLsbD j) = _
        have grow : w*(i+1) = w*i+w := Nat.mul_succ w i
        by_cases ge : w ≤ j
        · rw [BitVec.getLsbD_of_ge v j ge,Bool.or_false,decide_eq_true ge,Bool.true_and,← Nat.mod_eq_sub_mod ge]
          congr 1
          exact decide_eq_decide.mpr (by omega)
        · rw [decide_eq_false ge,Bool.false_and,Bool.false_or,Nat.mod_eq_of_lt (by omega),
            decide_eq_true (by omega : j < w*(i+1)),Bool.true_and])
    exact ⟨g,run,bits,fun p ne => (frame p ne).trans ((put_other _ _ _ _ ne).trans (put_other _ _ _ _ ne))⟩

theorem replicate_bits (h : Heap) (r : Nat) (op : LBits) (n : Nat) (w count : Nat) (v : BitVec w)
    (x : Holds h op v) (times : h n = (count : Int)) (small : count < 2^31) (fit : w*count < 2^64)
    (distinct : op.bits ≠ r) : Gives h r [r] (replicateBits h r op n) (v.replicate count) := by
  have vc : (getUi (h n)).toNat = count := by rw [times,getUi_small count (by omega)]
  obtain ⟨g,run,bits,frame⟩ := replicate_steps r op.bits op.len (getUi (h n)) w v x.len (by omega) distinct
    (getUi (h n)).toNat 0 0 (put h r (setUi 0)) (by omega) (by rw [put_other _ _ _ _ distinct,x.val])
    (put_same _ _ _) (fun j => by simp)
  unfold replicateBits
  simp only
  rw [run]
  refine ⟨_,rfl,⟨?_,value_of_bits _ fun j => ?_⟩,fun p out => ?_⟩
  · simp only
    rw [BitVec.toNat_mul,x.len,vc,Nat.mod_eq_of_lt fit]
  · simp only
    rw [bits,vc,BitVec.getLsbD_replicate]
  · simp at out
    exact (frame p out).trans (put_other _ _ _ _ out)

/-! ## Slices of integers -/

theorem ofInt_bit (len : Nat) (x : Int) (j : Nat) :
    (BitVec.ofInt len x).getLsbD j = (decide (j < len) && tstbit x j) := by
  have pos : 0 < 2^len := Nat.two_pow_pos len
  have value : ((BitVec.ofInt len x).toNat : Int) = land x (((2^len : Nat) : Int) - 1) := by
    rw [land_mask,BitVec.toNat_ofInt,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have bits : tstbit ((BitVec.ofInt len x).toNat : Int) j = (BitVec.ofInt len x).getLsbD j := rfl
  rw [← bits,value,tstbit_land,show ((2^len : Nat) : Int) - 1 = ((2^len-1 : Nat) : Int) by omega,
    tstbit_nat,Nat.testBit_two_pow_sub_one,Bool.and_comm]

theorem shifted_bit (x : Int) (s j : Nat) : tstbit (x >>> s) j = tstbit x (s+j) := by
  cases x with
  | ofNat m =>
    change (m >>> s).testBit j = m.testBit (s+j)
    exact Nat.testBit_shiftRight ..
  | negSucc m =>
    change (!(m >>> s).testBit j) = !m.testBit (s+j)
    rw [Nat.testBit_shiftRight]

/-- Bits start to start+len-1 of an integer of either sign, in two's complement. -/
theorem get_slice_int (h : Heap) (r l n s : Nat) (start len : Nat) (hs : h s = (start : Int))
    (hl : h l = (len : Int)) (short : len < 2^64) (fit : start + len ≤ 2^64) (low : start < 2^64)
    (distinct : n ≠ r) : Gives h r [r] (getSliceInt h r l n s) (BitVec.ofInt len (h n >>> start)) := by
  have vs : (getUi (h s)).toNat = start := by rw [hs,getUi_small start low]
  have vl : (getUi (h l)).toNat = len := by rw [hl,getUi_small len short]
  unfold getSliceInt
  simp only
  rw [up_ends,vl]
  obtain ⟨bits,frame⟩ := steps_bits
    (fun i g => if tstbit (g n) (i+getUi (h s)).toNat then put g r (setbit (g r) i) else g)
    r 0 (put h r (setUi 0)) (fun i b => b || tstbit (h n) (start+i)) len (by omega) (by
      intro i g lt same
      have cell : g n = h n := by rw [same n distinct,put_other _ _ _ _ distinct]
      have pos : (BitVec.ofNat 64 i + getUi (h s)).toNat = start+i := by
        rw [BitVec.toNat_add,vs,BitVec.toNat_ofNat]; omega
      have value : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      simp only [pos,cell]
      by_cases b : tstbit (h n) (start+i) = true
      · rw [if_pos b]
        refine ⟨fun j => ?_,fun p ne => by simp [put,ne]⟩
        rw [put_same,tstbit_setbit,value]
        by_cases eq : j = i
        · subst eq; simp [b]
        · simp [eq,Ne.symm eq]
      · rw [if_neg b]
        refine ⟨fun j => ?_,fun _ _ => rfl⟩
        simp [b])
  refine ⟨_,rfl,⟨vl,value_of_bits _ fun j => ?_⟩,fun p out => ?_⟩
  · simp only
    rw [bits,put_same,ofInt_bit,shifted_bit]
    have zero : tstbit (setUi 0) j = false := by simp [setUi,tstbit]
    rw [zero]
    by_cases lt : j < len
    · simp [lt]
    · simp [lt]
  · simp at out
    exact (frame p out).trans (put_other _ _ _ _ out)

/-- Every bit of the result, which determines the integer by tstbit_ext. -/
theorem set_slice_int (h : Heap) (r n s : Nat) (part : LBits) (start w : Nat) (y : BitVec w)
    (hs : h s = (start : Int)) (hy : Holds h part y) (low : start < 2^64) (fit : start + w ≤ 2^64)
    (distinct : part.bits ≠ r) :
    ∃ g, setSliceInt h r n s part = some g ∧
      (∀ j, tstbit (g r) j = if start ≤ j ∧ j < start+w then y.getLsbD (j-start) else tstbit (h n) j) ∧
      ∀ p, p ≠ r → g p = h p := by
  have vs : (getUi (h s)).toNat = start := by rw [hs,getUi_small start low]
  unfold setSliceInt
  simp only
  rw [up_ends,hy.len]
  obtain ⟨bits,frame⟩ := steps_bits (move r part.bits (getUi (h s))) r start (put h r (h n))
    (fun i _ => y.getLsbD i) w fit (by
      intro i g lt same
      have cell : tstbit (g part.bits) i = y.getLsbD i := by
        rw [same _ distinct,put_other _ _ _ _ distinct,hy.bit]
      have pos : (BitVec.ofNat 64 i + getUi (h s)).toNat = start+i := by
        rw [BitVec.toNat_add,vs,BitVec.toNat_ofNat]; omega
      have value : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      simp only [move,value,cell]
      by_cases b : y.getLsbD i = true
      · rw [if_pos b]
        refine ⟨fun j => ?_,fun p ne => by simp [put,ne]⟩
        rw [put_same,tstbit_setbit,pos]
        by_cases eq : j = start+i
        · subst eq; simp [b]
        · simp [eq,Ne.symm eq]
      · rw [if_neg b]
        refine ⟨fun j => ?_,fun p ne => by simp [put,ne]⟩
        rw [put_same,tstbit_clrbit,pos]
        by_cases eq : j = start+i
        · subst eq; simp [b]
        · simp [eq,Ne.symm eq])
  exact ⟨_,rfl,fun j => by rw [bits,put_same],fun p ne => (frame p ne).trans (put_other _ _ _ _ ne)⟩

/-! ## Uses that give a different answer -/

/-- arith_shiftr over its operand tests the sign bit after the shift has cleared it: 4 and not 12. -/
theorem arith_shiftr_in_place :
    value (arithShiftr (bank 8 1 0 0 0) 1 ⟨4,1⟩ 2) 1 = some (4,4) ∧
    value (arithShiftr (bank 8 1 0 0 0) 3 ⟨4,1⟩ 2) 3 = some (4,12) ∧
    ((8#4).sshiftRight 1).toNat = 12 := by decide

/-- replicate_bits over its operand clears it before reading: 0 and not 15. -/
theorem replicate_in_place :
    value (replicateBits (bank 3 2 0 0 0) 1 ⟨2,1⟩ 2) 1 = some (4,0) ∧
    value (replicateBits (bank 3 2 0 0 0) 3 ⟨2,1⟩ 2) 3 = some (4,15) := by decide

/-- From 2^31 copies on, the int counter overflows and C gives the call no meaning. -/
theorem replicate_overflow (r src : Nat) (len count : U64) (many : 2^31 ≤ count.toNat) (k i : Nat) (h : Heap)
    (small : i < 2^31) : replicateLoop r src len count k i h = none := by
  induction k generalizing i h with
  | zero => rfl
  | succ k ih =>
    rw [replicateLoop,if_pos (by omega)]
    simp only
    by_cases next : i+1 < 2^31
    · rw [if_pos next]; exact ih _ _ next
    · rw [if_neg next]

#print axioms neq_loop
#print axioms neq_bits
#print axioms undefined_lbits
#print axioms fill_ends
#print axioms arith_shiftr
#print axioms replicate_steps
#print axioms replicate_bits
#print axioms ofInt_bit
#print axioms shifted_bit
#print axioms get_slice_int
#print axioms set_slice_int
#print axioms arith_shiftr_in_place
#print axioms replicate_in_place
#print axioms replicate_overflow
end NiuePay.RuntimeMixedMore
