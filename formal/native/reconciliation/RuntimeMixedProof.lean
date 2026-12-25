import RuntimeMixedModel

/- The Sail result of each helper, for every width below 2^64 and every operand that meets
   the stated precondition. Addresses are arbitrary, so a result may share the cell of an
   operand unless a hypothesis excludes it. RuntimeMixedGuards.lean shows that each such
   exclusion is needed. -/
namespace NiuePay.RuntimeMixed
set_option autoImplicit false

/-! ## Bits of unbounded integers -/

theorem tstbit_nat (n i : Nat) : tstbit (n : Int) i = n.testBit i := rfl

theorem tstbit_ext {x y : Int} (same : ∀ i, tstbit x i = tstbit y i) : x = y := by
  have far (m n : Nat) : ∃ i, m.testBit i = false ∧ n.testBit i = false :=
    ⟨m+n,Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.le_add_right m n) Nat.lt_two_pow_self),
      Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.le_add_left n m) Nat.lt_two_pow_self)⟩
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact congrArg Int.ofNat (Nat.eq_of_testBit_eq same)
    | negSucc n =>
      obtain ⟨i,a,b⟩ := far m n
      have := same i
      simp [tstbit,a,b] at this
  | negSucc m =>
    cases y with
    | ofNat n =>
      obtain ⟨i,a,b⟩ := far m n
      have := same i
      simp [tstbit,a,b] at this
    | negSucc n =>
      refine congrArg Int.negSucc (Nat.eq_of_testBit_eq fun i => ?_)
      have := same i
      simpa [tstbit] using this

theorem add_bit (m i j : Nat) (clear : m.testBit i = false) :
    (m + 2^i).testBit j = (m.testBit j || decide (i = j)) := by
  rw [disjoint]
  · simp [Nat.testBit_two_pow]
  · apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
    by_cases eq : i = k
    · subst eq; simp [clear]
    · simp [eq]

theorem sub_bit (m i j : Nat) (set : m.testBit i = true) :
    2^i ≤ m ∧ (m - 2^i).testBit j = (m.testBit j && !decide (i = j)) := by
  have only : m &&& 2^i = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases eq : i = k
    · subst eq; simp [set]
    · simp [eq]
  refine ⟨Nat.ge_two_pow_of_testBit set,?_⟩
  have := without m (2^i) j
  rw [only] at this
  rw [this,Nat.testBit_two_pow]

theorem tstbit_flip (x : Int) (i j : Nat) :
    tstbit (if tstbit x i then x - ((2^i : Nat) : Int) else x + ((2^i : Nat) : Int)) j =
      (tstbit x j ^^ decide (i = j)) := by
  cases x with
  | ofNat m =>
    simp only [tstbit]
    by_cases b : m.testBit i = true
    · obtain ⟨le,bits⟩ := sub_bit m i j b
      have eq : Int.ofNat m - ((2^i : Nat) : Int) = Int.ofNat (m - 2^i) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [if_pos b,eq]
      dsimp only
      rw [bits]
      by_cases same : i = j
      · subst same; simp [b]
      · simp [same]
    · have b : m.testBit i = false := by simpa using b
      have eq : Int.ofNat m + ((2^i : Nat) : Int) = Int.ofNat (m + 2^i) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [if_neg (by simp [b]),eq]
      dsimp only
      rw [add_bit m i j b]
      by_cases same : i = j
      · subst same; simp [b]
      · simp [same]
  | negSucc m =>
    simp only [tstbit]
    by_cases b : m.testBit i = true
    · obtain ⟨le,bits⟩ := sub_bit m i j b
      have eq : Int.negSucc m + ((2^i : Nat) : Int) = Int.negSucc (m - 2^i) := by
        simp only [Int.negSucc_eq]; omega
      rw [if_neg (by simp [b]),eq]
      dsimp only
      rw [bits]
      by_cases same : i = j
      · subst same; simp [b]
      · simp [same]
    · have b : m.testBit i = false := by simpa using b
      have eq : Int.negSucc m - ((2^i : Nat) : Int) = Int.negSucc (m + 2^i) := by
        simp only [Int.negSucc_eq]; omega
      rw [if_pos (by simp [b]),eq]
      dsimp only
      rw [add_bit m i j b]
      by_cases same : i = j
      · subst same; simp [b]
      · simp [same]

theorem tstbit_combit (x : Int) (i : U64) (j : Nat) :
    tstbit (combit x i) j = (tstbit x j ^^ decide (i.toNat = j)) := tstbit_flip x i.toNat j

theorem tstbit_setbit (x : Int) (i : U64) (j : Nat) :
    tstbit (setbit x i) j = (tstbit x j || decide (i.toNat = j)) := by
  have flip := tstbit_flip x i.toNat j
  unfold setbit
  by_cases b : tstbit x i.toNat = true
  · rw [if_pos b]
    by_cases same : i.toNat = j
    · subst same; simp [b]
    · simp [same]
  · rw [if_neg b] at flip ⊢
    rw [flip]
    by_cases same : i.toNat = j
    · subst same; simp [b]
    · simp [same]

theorem tstbit_clrbit (x : Int) (i : U64) (j : Nat) :
    tstbit (clrbit x i) j = (tstbit x j && !decide (i.toNat = j)) := by
  have flip := tstbit_flip x i.toNat j
  unfold clrbit
  by_cases b : tstbit x i.toNat = true
  · rw [if_pos b] at flip ⊢
    rw [flip]
    by_cases same : i.toNat = j
    · subst same; simp [b]
    · simp [same]
  · rw [if_neg b]
    by_cases same : i.toNat = j
    · subst same; simpa using b
    · simp [same]

/-! ## Representation -/

/-- A canonical descriptor: the length is the width, the cell is the unsigned value. -/
structure Holds (h : Heap) (d : LBits) {w : Nat} (v : BitVec w) : Prop where
  len : d.len.toNat = w
  val : h d.bits = (v.toNat : Int)

/-- The helper returns v in cell r, and writes no cell outside the list. -/
def Gives (h : Heap) (r : Nat) (writes : List Nat) (o : Option Out) {w : Nat} (v : BitVec w) : Prop :=
  ∃ out, o = some out ∧ Holds out.heap ⟨out.len,r⟩ v ∧ ∀ p, p ∉ writes → out.heap p = h p

theorem Holds.bit {h : Heap} {d : LBits} {w : Nat} {v : BitVec w} (x : Holds h d v) (i : Nat) :
    tstbit (h d.bits) i = v.getLsbD i := by
  rw [x.val,tstbit_nat]; rfl

theorem Holds.fits {h : Heap} {d : LBits} {w : Nat} {v : BitVec w} (x : Holds h d v) : w < 2^64 := by
  rw [← x.len]; exact d.len.isLt

theorem value_of_bits {w : Nat} {x : Int} (v : BitVec w) (same : ∀ i, tstbit x i = v.getLsbD i) :
    x = (v.toNat : Int) := tstbit_ext fun i => by rw [same,tstbit_nat]; rfl

theorem put_same (h : Heap) (p : Nat) (v : Int) : put h p v p = v := by simp [put]
theorem put_other (h : Heap) (p q : Nat) (v : Int) (ne : q ≠ p) : put h p v q = h q := by simp [put,ne]

theorem getUi_nat (n : Nat) : getUi (n : Int) = BitVec.ofNat 64 n := by simp [getUi]

theorem getUi_small (n : Nat) (fit : n < 2^64) : (getUi (n : Int)).toNat = n := by
  rw [getUi_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

/-! ## Loops -/

def steps (body : U64 → Heap → Heap) : Nat → Heap → Heap
  | 0,h => h
  | n+1,h => body (BitVec.ofNat 64 n) (steps body n h)

theorem up_steps (bound : U64) (body : U64 → Heap → Heap) (h : Heap) (left i : Nat)
    (count : i + left = bound.toNat) :
    up bound body (left+1) (BitVec.ofNat 64 i) (steps body i h) = some (steps body bound.toNat h) := by
  have small := bound.isLt
  induction left generalizing i with
  | zero =>
    have eq : i = bound.toNat := by omega
    subst eq
    simp [up]
  | succ left ih =>
    have lt : BitVec.ofNat 64 i < bound := by
      rw [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
    have next : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [up,if_pos lt,next]
    exact ih (i+1) (by omega)

/-- The upward loop ends, after exactly `bound` steps. -/
theorem up_ends (bound : U64) (body : U64 → Heap → Heap) (h : Heap) :
    up bound body (bound.toNat+1) 0 h = some (steps body bound.toNat h) :=
  up_steps bound body h bound.toNat 0 (by omega)

/-- What the bits of cell r are after n steps that each touch only the bit i + start. -/
theorem steps_bits (body : U64 → Heap → Heap) (r start : Nat) (h : Heap) (f : Nat → Bool → Bool)
    (n : Nat) (fit : start + n ≤ 2^64)
    (one : ∀ i g, i < n → (∀ p, p ≠ r → g p = h p) →
      (∀ j, tstbit (body (BitVec.ofNat 64 i) g r) j =
        if j = start+i then f i (tstbit (g r) j) else tstbit (g r) j) ∧
      ∀ p, p ≠ r → body (BitVec.ofNat 64 i) g p = g p) :
    (∀ j, tstbit (steps body n h r) j =
      if start ≤ j ∧ j < start+n then f (j-start) (tstbit (h r) j) else tstbit (h r) j) ∧
    ∀ p, p ≠ r → steps body n h p = h p := by
  induction n with
  | zero => exact ⟨fun j => by simp [steps,show ¬(start ≤ j ∧ j < start) by omega],fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨bits,frame⟩ := ih (by omega) (fun i g lt => one i g (by omega))
    obtain ⟨last,keep⟩ := one n (steps body n h) (by omega) frame
    refine ⟨fun j => ?_,fun p ne => by rw [steps,keep p ne,frame p ne]⟩
    rw [steps,last,bits]
    by_cases eq : j = start+n
    · subst eq
      simp [show ¬(start+n < start+n) by omega,show start+n < start+(n+1) by omega]
    · simp only [if_neg eq]
      by_cases inside : start ≤ j ∧ j < start+n
      · rw [if_pos inside,if_pos (by omega)]
      · rw [if_neg inside,if_neg (by omega)]

/-! ## Conversions -/

theorem sail_int_get_ui (h : Heap) (op n : Nat) (value : h op = (n : Int)) (fit : n < 2^64) :
    (sailIntGetUi h op).toNat = n := by
  rw [sailIntGetUi,value,getUi_small n fit]

theorem convert_mach_int_of_sail_int (h : Heap) (op : Nat) (lo : -2^63 ≤ h op) (hi : h op < 2^63) :
    ∃ x, machOfInt h op = some x ∧ x.toInt = h op := by
  refine ⟨BitVec.ofInt 64 (h op),by unfold machOfInt getSi; rw [if_pos ⟨lo,hi⟩],?_⟩
  rw [BitVec.toInt_ofInt,Int.bmod_eq_of_le] <;> omega

theorem convert_sail_int_of_mach_int (h : Heap) (r : Nat) (op : U64) :
    intOfMach h r op r = op.toInt ∧ (∀ p, p ≠ r → intOfMach h r op p = h p) ∧
    machOfInt (intOfMach h r op) r = some op := by
  have lo := BitVec.le_toInt op
  have hi := BitVec.toInt_lt (x := op)
  refine ⟨by simp [intOfMach,put,setSi],fun p ne => by simp [intOfMach,put,ne],?_⟩
  simp only [machOfInt,intOfMach,put_same,setSi,getSi]
  rw [if_pos ⟨by simpa using lo,by simpa using hi⟩,BitVec.ofInt_toInt]

/-- The low 64 bits at every width. This is the whole value when w ≤ 64. -/
theorem convert_fbits_of_lbits (h : Heap) (op : LBits) (w : Nat) (v : BitVec w) (x : Holds h op v) :
    fbitsOfLbits h op = v.setWidth 64 ∧ (w ≤ 64 → (fbitsOfLbits h op).toNat = v.toNat) := by
  have low : fbitsOfLbits h op = v.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [fbitsOfLbits,x.val,getUi_nat,BitVec.toNat_ofNat,BitVec.toNat_setWidth]
  refine ⟨low,fun small => ?_⟩
  rw [low,BitVec.toNat_setWidth,Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) small)

theorem convert_sbits_of_lbits (h : Heap) (op : LBits) (w : Nat) (v : BitVec w) (x : Holds h op v) :
    (sbitsOfLbits h op).1.toNat = w ∧ (sbitsOfLbits h op).2 = v.setWidth 64 ∧
    (w ≤ 64 → (sbitsOfLbits h op).2.toNat = v.toNat) :=
  ⟨x.len,(convert_fbits_of_lbits h op w v x).1,(convert_fbits_of_lbits h op w v x).2⟩

theorem mask_value (len : U64) (small : len.toNat ≤ 64) :
    (safeRshift (BitVec.allOnes 64) (64 - len)).toNat = 2^len.toNat - 1 := by
  have sub : (64 - len : U64).toNat = 64 - len.toNat := by
    rw [BitVec.toNat_sub]; simp; omega
  unfold safeRshift
  by_cases zero : len.toNat = 0
  · rw [if_pos (by rw [BitVec.le_def,sub]; simp [zero])]
    simp [zero]
  · rw [if_neg (by rw [BitVec.le_def,sub]; simp; omega),sub]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [BitVec.toNat_ushiftRight,Nat.testBit_shiftRight,BitVec.toNat_allOnes,
      Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_decide]
    omega

/-- The conversion keeps the lowest len bits, so a value with stray high bits becomes canonical. -/
theorem convert_lbits_of_fbits (h : Heap) (r : Nat) (op len : U64) (small : len.toNat ≤ 64) :
    Gives h r [r] (some (lbitsOfFbits h r op len)) (op.setWidth len.toNat) := by
  refine ⟨_,rfl,⟨rfl,?_⟩,fun p out => by simp at out; simp [lbitsOfFbits,put,out]⟩
  simp only [lbitsOfFbits,put_same,setUi]
  rw [BitVec.toNat_and,mask_value len small,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_setWidth]

theorem convert_lbits_of_sbits (h : Heap) (r : Nat) (op : U64 × U64) (small : op.1.toNat ≤ 64) :
    Gives h r [r] (some (lbitsOfSbits h r op)) (op.2.setWidth op.1.toNat) :=
  convert_lbits_of_fbits h r op.2 op.1 small

theorem copy_lbits (h : Heap) (r : Nat) (op : LBits) (w : Nat) (v : BitVec w) (x : Holds h op v) :
    Gives h r [r] (some (copyLbits h r op)) v :=
  ⟨_,rfl,⟨x.len,by simp [copyLbits,put,x.val]⟩,fun p out => by simp at out; simp [copyLbits,put,out]⟩

theorem sail_unsigned (h : Heap) (r : Nat) (op : LBits) (w : Nat) (v : BitVec w) (x : Holds h op v) :
    sailUnsigned h r op r = (v.toNat : Int) ∧ ∀ p, p ≠ r → sailUnsigned h r op p = h p :=
  ⟨by simp [sailUnsigned,put,x.val],fun p ne => by simp [sailUnsigned,put,ne]⟩

theorem length_lbits (h : Heap) (r : Nat) (op : LBits) (w : Nat) (v : BitVec w) (x : Holds h op v) :
    lengthLbits h r op r = (w : Int) ∧ ∀ p, p ≠ r → lengthLbits h r op p = h p :=
  ⟨by simp [lengthLbits,put,setUi,x.len],fun p ne => by simp [lengthLbits,put,ne]⟩

theorem sail_signed (h : Heap) (r tmp : Nat) (op : LBits) (w : Nat) (v : BitVec w)
    (x : Holds h op v) (rt : r ≠ tmp) :
    sailSigned h r tmp op r = v.toInt ∧ ∀ p, p ≠ r → p ≠ tmp → sailSigned h r tmp op p = h p := by
  have small := x.fits
  unfold sailSigned
  by_cases zero : op.len = 0
  · have w0 : w = 0 := by rw [← x.len,zero]; rfl
    subst w0
    have nil : v = 0#0 := BitVec.eq_nil v
    subst nil
    simp only [if_pos zero]
    exact ⟨by simp [put,setUi],fun p ne _ => by simp [put,ne]⟩
  · have wpos : 0 < w := by
      rcases Nat.eq_zero_or_pos w with eq | pos
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [x.len,eq]; rfl)) zero
      · exact pos
    have sign : (op.len - 1).toNat = w-1 := by
      rw [BitVec.toNat_sub,x.len]; simp; omega
    simp only [if_neg zero]
    have cell : put h r (h op.bits) op.bits = (v.toNat : Int) := by
      by_cases eq : op.bits = r
      · simp [put,eq,← x.val]
      · simp [put,eq,x.val]
    rw [cell,sign,tstbit_nat]
    have msb : v.toNat.testBit (w-1) = v.msb := by
      rw [BitVec.msb_eq_getLsbD_last]; rfl
    by_cases top : v.toNat.testBit (w-1) = true
    · rw [if_pos top]
      have ge := Nat.ge_two_pow_of_testBit top
      refine ⟨?_,fun p a b => by simp [put,a,b]⟩
      simp only [put,rt,Ne.symm rt,ite_true,ite_false,x.val,mul2exp,combit,sign,tstbit_nat,top,setUi]
      rw [BitVec.toInt_eq_msb_cond,← msb,if_pos top]
      have two : 2^w = 2 * 2^(w-1) := by rw [← Nat.pow_succ']; congr 1; omega
      rw [two]
      push_cast
      simp
      omega
    · rw [if_neg top]
      refine ⟨?_,fun p a _ => by simp [put,a]⟩
      rw [put_same,x.val,BitVec.toInt_eq_msb_cond,← msb,if_neg top]

/-! ## Arithmetic -/

theorem normalize_cell (h : Heap) (r tmp : Nat) (len : U64) (rt : r ≠ tmp) :
    normalize h r tmp len r = h r % ((2^len.toNat : Nat) : Int) := by
  have key : normalize h r tmp len r = land (h r) (((2^len.toNat : Nat) : Int) - 1) := by
    simp [normalize,put,rt,mul2exp,setUi]
  rw [key,land_mask]

theorem normalize_frame (h : Heap) (r tmp : Nat) (len : U64) (p : Nat) (a : p ≠ r) (b : p ≠ tmp) :
    normalize h r tmp len p = h p := by simp [normalize,put,a,b]

/-- normalize_lbits after any integer result: the residue, whatever its sign or size. -/
theorem normalized (h : Heap) (r tmp : Nat) (len : U64) (x : Int) (rt : r ≠ tmp) :
    Gives h r [r,tmp] (some ⟨normalize (put h r x) r tmp len,len⟩) (BitVec.ofInt len.toNat x) := by
  refine ⟨_,rfl,⟨rfl,?_⟩,fun p out => ?_⟩
  · simp only
    rw [normalize_cell _ r tmp len rt,put_same,BitVec.toNat_ofInt,Int.toNat_of_nonneg]
    exact Int.emod_nonneg _ (by have := Nat.two_pow_pos len.toNat; omega)
  · simp at out
    exact (normalize_frame _ r tmp len p out.1 out.2).trans (put_other _ _ _ _ out.1)

theorem retype {h : Heap} {r : Nat} {writes : List Nat} {o : Option Out} {a b : Nat} {v : BitVec a}
    {u : BitVec b} (g : Gives h r writes o v) (len : a = b) (same : v.toNat = u.toNat) :
    Gives h r writes o u := by
  obtain ⟨out,eq,x,frame⟩ := g
  exact ⟨out,eq,⟨x.len.trans len,by rw [x.val,same]⟩,frame⟩

theorem add_bits (h : Heap) (r tmp : Nat) (a b : LBits) (w : Nat) (x y : BitVec w)
    (hx : Holds h a x) (hy : Holds h b y) (rt : r ≠ tmp) :
    Gives h r [r,tmp] (some (addBits h r tmp a b)) (x + y) := by
  refine retype (normalized h r tmp a.len (h a.bits + h b.bits) rt) hx.len ?_
  rw [hx.val,hy.val,hx.len,BitVec.toNat_ofInt,BitVec.toNat_add]
  norm_cast

theorem sub_bits (h : Heap) (r tmp : Nat) (a b : LBits) (w : Nat) (x y : BitVec w)
    (hx : Holds h a x) (hy : Holds h b y) (rt : r ≠ tmp) :
    Gives h r [r,tmp] (subBits h r tmp a b) (x - y) := by
  have same : a.len = b.len := BitVec.eq_of_toNat_eq (hx.len.trans hy.len.symm)
  rw [subBits,if_pos same]
  refine retype (normalized h r tmp a.len (h a.bits - h b.bits) rt) hx.len ?_
  rw [hx.val,hy.val,hx.len,BitVec.toNat_ofInt,BitVec.toNat_sub]
  have lt := y.isLt
  have shift : ((x.toNat : Int) - y.toNat) % ((2^w : Nat) : Int) =
      (((2^w - y.toNat + x.toNat : Nat) : Int)) % ((2^w : Nat) : Int) := by
    rw [show ((2^w - y.toNat + x.toNat : Nat) : Int) = (x.toNat - y.toNat : Int) + ((2^w : Nat) : Int) by omega,
      Int.add_emod_right]
  rw [shift]
  norm_cast

/-- Adding a sail_int of any sign and size. -/
theorem add_bits_int (h : Heap) (r tmp : Nat) (a : LBits) (b w : Nat) (x : BitVec w)
    (hx : Holds h a x) (rt : r ≠ tmp) :
    Gives h r [r,tmp] (some (addBitsInt h r tmp a b)) (x + BitVec.ofInt w (h b)) := by
  refine retype (normalized h r tmp a.len (h a.bits + h b) rt) hx.len ?_
  rw [hx.val,hx.len]
  congr 1
  rw [BitVec.ofInt_add,BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem sub_bits_int (h : Heap) (r tmp : Nat) (a : LBits) (b w : Nat) (x : BitVec w)
    (hx : Holds h a x) (rt : r ≠ tmp) :
    Gives h r [r,tmp] (some (subBitsInt h r tmp a b)) (x - BitVec.ofInt w (h b)) := by
  refine retype (normalized h r tmp a.len (h a.bits - h b) rt) hx.len ?_
  rw [hx.val,hx.len]
  congr 1
  rw [BitVec.sub_eq_add_neg,← BitVec.ofInt_neg,Int.sub_eq_add_neg,BitVec.ofInt_add,
    BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]

/-! ## Logic -/

theorem placed {w : Nat} (h : Heap) (r : Nat) (len : U64) (x : Int) (v : BitVec w)
    (width : len.toNat = w) (same : ∀ i, tstbit x i = v.getLsbD i) :
    Gives h r [r] (some ⟨put h r x,len⟩) v :=
  ⟨_,rfl,⟨width,by simp only [put_same]; exact value_of_bits v same⟩,
    fun p out => by simp at out; simp [put,out]⟩

theorem and_bits (h : Heap) (r : Nat) (a b : LBits) (w : Nat) (x y : BitVec w)
    (hx : Holds h a x) (hy : Holds h b y) : Gives h r [r] (andBits h r a b) (x &&& y) := by
  rw [andBits,if_pos (BitVec.eq_of_toNat_eq (hx.len.trans hy.len.symm))]
  exact placed h r a.len _ _ hx.len fun i => by simp [tstbit_land,hx.bit,hy.bit]

theorem or_bits (h : Heap) (r : Nat) (a b : LBits) (w : Nat) (x y : BitVec w)
    (hx : Holds h a x) (hy : Holds h b y) : Gives h r [r] (orBits h r a b) (x ||| y) := by
  rw [orBits,if_pos (BitVec.eq_of_toNat_eq (hx.len.trans hy.len.symm))]
  exact placed h r a.len _ _ hx.len fun i => by simp [tstbit_lor,hx.bit,hy.bit]

theorem xor_bits (h : Heap) (r : Nat) (a b : LBits) (w : Nat) (x y : BitVec w)
    (hx : Holds h a x) (hy : Holds h b y) : Gives h r [r] (xorBits h r a b) (x ^^^ y) := by
  rw [xorBits,if_pos (BitVec.eq_of_toNat_eq (hx.len.trans hy.len.symm))]
  exact placed h r a.len _ _ hx.len fun i => by simp [tstbit_lxor,hx.bit,hy.bit]

theorem not_bits (h : Heap) (r : Nat) (op : LBits) (w : Nat) (v : BitVec w) (x : Holds h op v) :
    Gives h r [r] (notBits h r op) (~~~v) := by
  have small := x.fits
  rw [notBits,up_ends]
  obtain ⟨bits,frame⟩ := steps_bits (fun i g => put g r (combit (g r) i)) r 0 (put h r (h op.bits))
    (fun _ b => !b) op.len.toNat (by rw [x.len]; omega) (by
      intro i g lt _
      rw [x.len] at lt
      refine ⟨fun j => ?_,fun p ne => by simp [put,ne]⟩
      simp only [put_same,tstbit_combit,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      by_cases eq : j = i
      · subst eq; simp
      · simp [eq,Ne.symm eq])
  refine ⟨_,rfl,⟨x.len,value_of_bits _ fun j => ?_⟩,fun p out => ?_⟩
  · rw [bits,put_same,x.bit,x.len,BitVec.getLsbD_not]
    by_cases lt : j < w
    · simp [lt]
    · simp [lt,BitVec.getLsbD_of_ge v j (by omega)]
  · simp at out
    exact (frame p out).trans (put_other _ _ _ _ out)

theorem eq_loop (x y : Int) (bound : U64) (left i : Nat) (count : i + left = bound.toNat) :
    ∃ b, eqLoop x y bound (left+1) (BitVec.ofNat 64 i) = some b ∧
      (b = true ↔ ∀ j, i ≤ j → j < bound.toNat → tstbit x j = tstbit y j) := by
  have small := bound.isLt
  induction left generalizing i with
  | zero =>
    have done : ¬ BitVec.ofNat 64 i < bound := by
      rw [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨true,by rw [eqLoop,if_neg done],by simp only [true_iff]; intro j a b; omega⟩
  | succ left ih =>
    have value : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have lt : BitVec.ofNat 64 i < bound := by rw [BitVec.lt_def,value]; omega
    have next : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [eqLoop,if_pos lt,value]
    by_cases same : tstbit x i = tstbit y i
    · obtain ⟨b,run,meaning⟩ := ih (i+1) (by omega)
      refine ⟨b,by rw [if_neg (by simp [same]),next,run],meaning.trans ?_⟩
      constructor
      · intro all j a b
        by_cases eq : j = i
        · subst eq; exact same
        · exact all j (by omega) b
      · intro all j a b
        exact all j (by omega) b
    · refine ⟨false,by rw [if_pos (by simpa using same)],?_⟩
      simp only [Bool.false_eq_true,false_iff]
      intro all
      exact same (all i (Nat.le_refl _) (by omega))

theorem eq_bits (h : Heap) (a b : LBits) (w : Nat) (x y : BitVec w)
    (hx : Holds h a x) (hy : Holds h b y) : eqBits h a b = some (decide (x = y)) := by
  rw [eqBits,if_pos (BitVec.eq_of_toNat_eq (hx.len.trans hy.len.symm))]
  obtain ⟨c,run,meaning⟩ := eq_loop (h a.bits) (h b.bits) a.len a.len.toNat 0 (by omega)
  rw [show (0 : U64) = BitVec.ofNat 64 0 from rfl,run]
  congr 1
  rw [Bool.eq_iff_iff,meaning,decide_eq_true_eq,hx.len]
  constructor
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [← hx.bit,← hy.bit]
    exact all i (Nat.zero_le _) lt
  · intro eq j _ _
    rw [hx.bit,hy.bit,eq]

/-! ## Length changes -/

theorem zeros_lbits (h : Heap) (r n w : Nat) (len : h n = (w : Int)) (fit : w < 2^64) :
    Gives h r [r] (some (zeros h r n)) (0#w) :=
  placed h r (getUi (h n)) (setUi 0) _ (by rw [len,getUi_small w fit]) fun i => by
    simp [setUi,tstbit]

theorem zero_extend (h : Heap) (r n : Nat) (op : LBits) (w m : Nat) (v : BitVec w)
    (x : Holds h op v) (len : h n = (m : Int)) (fit : m < 2^64) (le : w ≤ m) :
    Gives h r [r] (zeroExtend h r op n) (v.setWidth m) := by
  have width : (getUi (h n)).toNat = m := by rw [len,getUi_small m fit]
  rw [zeroExtend,if_pos (by rw [BitVec.le_def,width,x.len]; exact le)]
  exact placed h r _ _ _ width fun i => by
    rw [x.bit,BitVec.getLsbD_setWidth]
    by_cases lt : i < m
    · simp [lt]
    · simp [lt,BitVec.getLsbD_of_ge v i (by omega)]

theorem sail_truncate (h : Heap) (r tmp n : Nat) (op : LBits) (w m : Nat) (v : BitVec w)
    (x : Holds h op v) (len : h n = (m : Int)) (le : m ≤ w) (rt : r ≠ tmp) :
    Gives h r [r,tmp] (truncate h r tmp op n) (v.setWidth m) := by
  have fit := x.fits
  have width : (getUi (h n)).toNat = m := by rw [len,getUi_small m (by omega)]
  rw [truncate,if_pos (by rw [BitVec.le_def,width,x.len]; exact le)]
  refine retype (normalized h r tmp _ (h op.bits) rt) width ?_
  rw [x.val,width,BitVec.toNat_ofInt,BitVec.toNat_setWidth]
  norm_cast

theorem down_ends (bound : U64) (r : Nat) (left i : Nat) (h : Heap) (small : i < 2^64)
    (low : 0 < bound.toNat) (count : bound.toNat + left = i+1) :
    ∃ g, down bound (fun i h => put h r (setbit (h r) i)) (left+1) (BitVec.ofNat 64 i) h = some g ∧
      (∀ j, tstbit (g r) j = (tstbit (h r) j || decide (bound.toNat ≤ j ∧ j ≤ i))) ∧
      ∀ p, p ≠ r → g p = h p := by
  induction left generalizing i h with
  | zero =>
    have stop : ¬ bound ≤ BitVec.ofNat 64 i := by
      rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]; omega
    refine ⟨h,by rw [down,if_neg stop],fun j => ?_,fun _ _ => rfl⟩
    simp [show ¬(bound.toNat ≤ j ∧ j ≤ i) by omega]
  | succ left ih =>
    have value : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    have go : bound ≤ BitVec.ofNat 64 i := by rw [BitVec.le_def,value]; omega
    have next : BitVec.ofNat 64 i - 1 = BitVec.ofNat 64 (i-1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub,value,BitVec.toNat_ofNat]; simp; omega
    obtain ⟨g,run,bits,frame⟩ := ih (i-1) (put h r (setbit (h r) (BitVec.ofNat 64 i))) (by omega) (by omega)
    refine ⟨g,by rw [down,if_pos go,next,run],fun j => ?_,fun p ne => by rw [frame p ne,put_other _ _ _ _ ne]⟩
    rw [bits,put_same,tstbit_setbit,value,Bool.or_assoc]
    congr 1
    by_cases eq : i = j
    · subst eq; simp; omega
    · simp only [eq,decide_false,Bool.false_or,decide_eq_decide]; omega

theorem sign_extend (h : Heap) (r n : Nat) (op : LBits) (w m : Nat) (v : BitVec w)
    (x : Holds h op v) (len : h n = (m : Int)) (fit : m < 2^64) (le : w ≤ m) :
    Gives h r [r] (signExtend h r op n) (v.signExtend m) := by
  have width : (getUi (h n)).toNat = m := by rw [len,getUi_small m fit]
  rw [signExtend,if_pos (by rw [BitVec.le_def,width,x.len]; exact le)]
  by_cases zero : w = 0
  · subst zero
    have none (i : Nat) : tstbit (h op.bits) i = false := by rw [x.bit]; simp
    simp only [none]
    exact placed h r _ _ _ width fun i => by
      rw [none,BitVec.getLsbD_signExtend]; simp [BitVec.eq_nil v]
  · have sign : (op.len - 1).toNat = w-1 := by
      have := x.len
      rw [BitVec.toNat_sub,x.len]; simp; omega
    have msb : tstbit (h op.bits) (w-1) = v.msb := by rw [x.bit,BitVec.msb_eq_getLsbD_last]
    simp only [sign,msb]
    by_cases top : v.msb = true
    · have last : getUi (h n) - 1 = BitVec.ofNat 64 (m-1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub,width]; simp; omega
      obtain ⟨g,run,bits,frame⟩ := down_ends op.len r (m-w) (m-1) (put h r (h op.bits))
        (by omega) (by rw [x.len]; omega) (by rw [x.len]; omega)
      rw [if_pos top,width,x.len,last,run]
      refine ⟨_,rfl,⟨width,value_of_bits _ fun j => ?_⟩,fun p out => ?_⟩
      · rw [bits,put_same,x.bit,x.len,BitVec.getLsbD_signExtend,top]
        by_cases a : j < w
        · simp [a,show j < m by omega,show ¬(w ≤ j ∧ j ≤ m-1) by omega]
        · by_cases b : j < m
          · simp [a,b,show w ≤ j ∧ j ≤ m-1 by omega]
          · simp [b,show ¬(w ≤ j ∧ j ≤ m-1) by omega,BitVec.getLsbD_of_ge v j (by omega)]
      · simp at out
        exact (frame p out).trans (put_other _ _ _ _ out)
    · rw [if_neg top]
      refine placed h r _ _ _ width fun j => ?_
      rw [x.bit,BitVec.getLsbD_signExtend]
      by_cases a : j < w
      · simp [a,show j < m by omega]
      · simp [a,top,BitVec.getLsbD_of_ge v j (by omega)]

theorem append_lbits (h : Heap) (r : Nat) (a b : LBits) (m n : Nat) (x : BitVec m) (y : BitVec n)
    (hx : Holds h a x) (hy : Holds h b y) (fit : m + n < 2^64) (distinct : b.bits ≠ r) :
    Gives h r [r] (some (append h r a b)) (x ++ y) := by
  refine ⟨_,rfl,⟨?_,value_of_bits _ fun j => ?_⟩,fun p out => by simp at out; simp [append,put,out]⟩
  · simp only [append]
    rw [BitVec.toNat_add,hx.len,hy.len,Nat.mod_eq_of_lt fit]
  · simp only [append,put_same,put_other _ _ _ _ distinct]
    rw [tstbit_lor,hy.bit,hx.val,mul2exp,hy.len,← Int.natCast_mul,tstbit_nat,← Nat.shiftLeft_eq,
      Nat.testBit_shiftLeft,BitVec.getLsbD_append]
    by_cases lt : j < n
    · simp [lt,show ¬ n ≤ j by omega]
    · rw [if_neg lt,BitVec.getLsbD_of_ge y j (by omega),decide_eq_true (by omega : n ≤ j),
        Bool.true_and,Bool.or_false]
      rfl

/-- The generated calls pass the same descriptor as result and first operand. The helper adds
    64 to the old length of the result, so this theorem is stated for that use. -/
theorem append_64 (h : Heap) (d : LBits) (chunk : U64) (w : Nat) (v : BitVec w)
    (x : Holds h d v) (fit : w + 64 < 2^64) :
    Gives h d.bits [d.bits] (some (append64 h d d chunk)) (v ++ chunk) := by
  refine ⟨_,rfl,⟨?_,?_⟩,fun p out => by simp at out; simp [append64,put,out]⟩
  · simp only [append64]
    rw [BitVec.toNat_add,x.len]
    exact Nat.mod_eq_of_lt fit
  · simp only [append64,put_same,mul2exp,setUi,x.val]
    rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt chunk.isLt,Nat.shiftLeft_eq,
      Int.natCast_add,Int.natCast_mul]
    rfl

/-! ## Bits and slices -/

theorem bitvector_access (h : Heap) (op : LBits) (n : Nat) (w i : Nat) (v : BitVec w)
    (x : Holds h op v) (index : h n = (i : Int)) (lt : i < w) :
    access h op n = (BitVec.ofBool (v.getLsbD i)).setWidth 64 := by
  have fit := x.fits
  rw [access,index,getUi_small i (by omega),x.bit]
  cases v.getLsbD i <;> rfl

/-- Sail's bitvector_update at one position. -/
def updated {w : Nat} (v : BitVec w) (i : Nat) (b : Bool) : BitVec w :=
  if b then v ||| BitVec.twoPow w i else v &&& ~~~BitVec.twoPow w i

theorem update_lbits (h : Heap) (r : Nat) (op : LBits) (n : Nat) (bit : U64) (w i : Nat) (v : BitVec w)
    (b : Bool) (x : Holds h op v) (index : h n = (i : Int)) (lt : i < w)
    (norm : bit = (BitVec.ofBool b).setWidth 64) :
    Gives h r [r] (some (updateLbits h r op n bit)) (updated v i b) := by
  have fit := x.fits
  have at_ : (getUi (h n)).toNat = i := by rw [index,getUi_small i (by omega)]
  refine ⟨_,rfl,⟨x.len,value_of_bits _ fun j => ?_⟩,fun p out => ?_⟩
  · cases b
    · have : bit = 0 := by rw [norm]; rfl
      simp only [updateLbits,this,if_true,put_same,tstbit_clrbit,at_,x.bit,updated,Bool.false_eq_true,if_false]
      rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_twoPow]
      by_cases inside : j < w
      · simp [inside,lt]
      · simp [BitVec.getLsbD_of_ge v j (by omega)]
    · have : ¬ bit = 0 := by rw [norm]; decide
      simp only [updateLbits,this,if_false,put_same,tstbit_setbit,at_,x.bit,updated,if_true]
      rw [BitVec.getLsbD_or,BitVec.getLsbD_twoPow]
      simp [lt]
  · simp at out
    simp only [updateLbits]
    split <;> simp [put,out]

theorem vector_subrange_lbits (h : Heap) (r tmp : Nat) (op : LBits) (nCell mCell : Nat) (w n m : Nat)
    (v : BitVec w) (x : Holds h op v) (hn : h nCell = (n : Int)) (hm : h mCell = (m : Int))
    (order : m ≤ n) (inside : n < w) (rt : r ≠ tmp) :
    Gives h r [r,tmp] (some (subrange h r tmp op nCell mCell)) (v.extractLsb n m) := by
  have fit := x.fits
  have vn : (getUi (h nCell)).toNat = n := by rw [hn,getUi_small n (by omega)]
  have vm : (getUi (h mCell)).toNat = m := by rw [hm,getUi_small m (by omega)]
  have len : (getUi (h nCell) - (getUi (h mCell) - 1)).toNat = n-m+1 := by
    rw [BitVec.toNat_sub,BitVec.toNat_sub,vn,vm]; simp; omega
  refine retype (normalized h r tmp _ (fdiv2exp (h op.bits) (getUi (h mCell))) rt) len ?_
  rw [len,x.val,fdiv2exp,vm,BitVec.toNat_ofInt,BitVec.extractLsb_toNat,Nat.shiftRight_eq_div_pow,
    Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
  norm_cast

theorem slice_lbits (h : Heap) (r : Nat) (op : LBits) (s l : Nat) (w start len : Nat) (v : BitVec w)
    (x : Holds h op v) (hs : h s = (start : Int)) (hl : h l = (len : Int)) (inside : start + len ≤ w)
    (distinct : op.bits ≠ r) :
    Gives h r [r] (slice h r op s l) (v.extractLsb' start len) := by
  have fit := x.fits
  have vs : (getUi (h s)).toNat = start := by rw [hs,getUi_small start (by omega)]
  have vl : (getUi (h l)).toNat = len := by rw [hl,getUi_small len (by omega)]
  have ok : getUi (h s) + getUi (h l) ≤ op.len := by
    rw [BitVec.le_def,BitVec.toNat_add,vs,vl,x.len,Nat.mod_eq_of_lt (by omega)]; exact inside
  rw [slice,if_pos ok]
  simp only
  rw [up_ends,vl]
  obtain ⟨bits,frame⟩ := steps_bits
    (fun i g => if tstbit (g op.bits) (i+getUi (h s)).toNat then put g r (setbit (g r) i) else g)
    r 0 (put h r (setUi 0)) (fun i b => b || v.getLsbD (start+i)) len (by omega) (by
      intro i g lt same
      have cell : g op.bits = (v.toNat : Int) := by
        rw [same op.bits distinct,put_other _ _ _ _ distinct,x.val]
      have pos : (BitVec.ofNat 64 i + getUi (h s)).toNat = start+i := by
        rw [BitVec.toNat_add,vs,BitVec.toNat_ofNat]; omega
      have value : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      have read : tstbit (g op.bits) (start+i) = v.getLsbD (start+i) := by rw [cell,tstbit_nat]; rfl
      simp only [pos,read]
      by_cases b : v.getLsbD (start+i) = true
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
  · rw [bits,put_same,BitVec.getLsbD_extractLsb']
    have zero : tstbit (setUi 0) j = false := by simp [setUi,tstbit]
    rw [zero]
    by_cases lt : j < len
    · simp [lt]
    · simp [lt]
  · simp at out
    exact (frame p out).trans (put_other _ _ _ _ out)

/-- Sail's update of the bits from start on by a shorter vector. -/
def inserted {w n : Nat} (v : BitVec w) (start : Nat) (y : BitVec n) : BitVec w :=
  (v &&& ~~~((BitVec.allOnes n).setWidth w <<< start)) ||| (y.setWidth w <<< start)

theorem inserted_bit {w n : Nat} (v : BitVec w) (start : Nat) (y : BitVec n) (fit : start+n ≤ w) (j : Nat) :
    (inserted v start y).getLsbD j =
      if start ≤ j ∧ j < start+n then y.getLsbD (j-start) else v.getLsbD j := by
  unfold inserted
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]
  by_cases inside : j < w
  · by_cases low : j < start
    · simp [inside,low,show ¬(start ≤ j) by omega]
    · by_cases high : j < start+n
      · simp [inside,low,show start ≤ j by omega,high,show j-start < n by omega,show j-start < w by omega]
      · simp [inside,low,high,show ¬(j-start < n) by omega,BitVec.getLsbD_of_ge y (j-start) (by omega)]
  · simp [inside,show ¬(j < start+n) by omega,BitVec.getLsbD_of_ge v j (by omega)]

/-- The common loop. The source may not be the result. The initial copy may be in place. -/
theorem moved (h : Heap) (r src : Nat) (len start count : U64) (w n : Nat) (v : BitVec w) (y : BitVec n)
    (first : h r = (v.toNat : Int)) (part : h src = (y.toNat : Int)) (width : len.toNat = w)
    (size : count.toNat = n) (inside : start.toNat + n ≤ w) (distinct : src ≠ r) :
    ∃ g, up count (move r src start) (count.toNat+1) 0 h = some g ∧
      Holds g ⟨len,r⟩ (inserted v start.toNat y) ∧ ∀ p, p ≠ r → g p = h p := by
  have small := len.isLt
  rw [up_ends,size]
  obtain ⟨bits,frame⟩ := steps_bits (move r src start) r start.toNat h (fun i _ => y.getLsbD i) n
    (by omega) (by
      intro i g lt same
      have cell : tstbit (g src) i = y.getLsbD i := by rw [same src distinct,part,tstbit_nat]; rfl
      have pos : (BitVec.ofNat 64 i + start).toNat = start.toNat+i := by
        rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
      have value : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      simp only [move,value,cell]
      by_cases b : y.getLsbD i = true
      · rw [if_pos b]
        refine ⟨fun j => ?_,fun p ne => by simp [put,ne]⟩
        rw [put_same,tstbit_setbit,pos]
        by_cases eq : j = start.toNat+i
        · subst eq; simp [b]
        · simp [eq,Ne.symm eq]
      · rw [if_neg b]
        refine ⟨fun j => ?_,fun p ne => by simp [put,ne]⟩
        rw [put_same,tstbit_clrbit,pos]
        by_cases eq : j = start.toNat+i
        · subst eq; simp [b]
        · simp [eq,Ne.symm eq])
  refine ⟨_,rfl,⟨width,value_of_bits _ fun j => ?_⟩,frame⟩
  rw [bits,inserted_bit v _ y inside,first,tstbit_nat]
  rfl

theorem set_slice (h : Heap) (r : Nat) (op : LBits) (s : Nat) (part : LBits) (w n start : Nat)
    (v : BitVec w) (y : BitVec n) (x : Holds h op v) (hy : Holds h part y) (hs : h s = (start : Int))
    (inside : start + n ≤ w) (distinct : part.bits ≠ r) :
    Gives h r [r] (setSlice h r op s part) (inserted v start y) := by
  have fit := x.fits
  have vs : (getUi (h s)).toNat = start := by rw [hs,getUi_small start (by omega)]
  obtain ⟨g,run,result,frame⟩ := moved (put h r (h op.bits)) r part.bits op.len (getUi (h s)) part.len
    w n v y (by rw [put_same,x.val]) (by rw [put_other _ _ _ _ distinct,hy.val]) x.len hy.len
    (by rw [vs]; exact inside) distinct
  rw [vs] at result
  exact ⟨⟨g,op.len⟩,by simp only [setSlice]; rw [run]; rfl,result,fun p out => by
    simp at out; exact (frame p out).trans (put_other _ _ _ _ out)⟩

theorem vector_update_subrange_lbits (h : Heap) (r : Nat) (op : LBits) (nCell mCell : Nat) (part : LBits)
    (w n m : Nat) (v : BitVec w) (y : BitVec (n-m+1)) (x : Holds h op v) (hy : Holds h part y)
    (hn : h nCell = (n : Int)) (hm : h mCell = (m : Int)) (order : m ≤ n) (inside : n < w)
    (distinct : part.bits ≠ r) :
    Gives h r [r] (updateSubrange h r op nCell mCell part) (inserted v m y) := by
  have fit := x.fits
  have vn : (getUi (h nCell)).toNat = n := by rw [hn,getUi_small n (by omega)]
  have vm : (getUi (h mCell)).toNat = m := by rw [hm,getUi_small m (by omega)]
  have len : (getUi (h nCell) - (getUi (h mCell) - 1)).toNat = n-m+1 := by
    rw [BitVec.toNat_sub,BitVec.toNat_sub,vn,vm]; simp; omega
  obtain ⟨g,run,result,frame⟩ := moved (put h r (h op.bits)) r part.bits op.len (getUi (h mCell))
    (getUi (h nCell) - (getUi (h mCell) - 1)) w (n-m+1) v y (by rw [put_same,x.val])
    (by rw [put_other _ _ _ _ distinct,hy.val]) x.len len (by rw [vm]; omega) distinct
  rw [vm] at result
  exact ⟨⟨g,op.len⟩,by simp only [updateSubrange]; rw [run]; rfl,result,fun p out => by
    simp at out; exact (frame p out).trans (put_other _ _ _ _ out)⟩

/-! ## Shifts -/

theorem shiftl_lbits (h : Heap) (r tmp : Nat) (op : LBits) (n : Nat) (w s : Nat) (v : BitVec w)
    (x : Holds h op v) (amount : h n = (s : Int)) (fit : s < 2^64) (rt : r ≠ tmp) :
    Gives h r [r,tmp] (some (shiftl h r tmp op n)) (v <<< s) := by
  refine retype (normalized h r tmp op.len _ rt) x.len ?_
  rw [x.val,x.len,mul2exp,amount,getUi_small s fit,BitVec.toNat_ofInt,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  norm_cast

theorem shiftr_lbits (h : Heap) (r : Nat) (op : LBits) (n : Nat) (w s : Nat) (v : BitVec w)
    (x : Holds h op v) (amount : h n = (s : Int)) (fit : s < 2^64) :
    Gives h r [r] (some (shiftr h r op n)) (v >>> s) := by
  refine ⟨_,rfl,⟨x.len,?_⟩,fun p out => by simp at out; simp [shiftr,put,out]⟩
  simp only [shiftr,put_same]
  rw [x.val,tdiv2exp,amount,getUi_small s fit,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Int.tdiv_eq_ediv_of_nonneg (by omega)]
  norm_cast

#print axioms tstbit_ext
#print axioms tstbit_combit
#print axioms tstbit_setbit
#print axioms tstbit_clrbit
#print axioms up_ends
#print axioms steps_bits
#print axioms down_ends
#print axioms sail_int_get_ui
#print axioms convert_mach_int_of_sail_int
#print axioms convert_sail_int_of_mach_int
#print axioms convert_fbits_of_lbits
#print axioms convert_sbits_of_lbits
#print axioms convert_lbits_of_fbits
#print axioms convert_lbits_of_sbits
#print axioms copy_lbits
#print axioms sail_unsigned
#print axioms sail_signed
#print axioms length_lbits
#print axioms normalized
#print axioms add_bits
#print axioms sub_bits
#print axioms add_bits_int
#print axioms sub_bits_int
#print axioms and_bits
#print axioms or_bits
#print axioms xor_bits
#print axioms not_bits
#print axioms eq_bits
#print axioms zeros_lbits
#print axioms zero_extend
#print axioms sail_truncate
#print axioms sign_extend
#print axioms append_lbits
#print axioms append_64
#print axioms bitvector_access
#print axioms update_lbits
#print axioms vector_subrange_lbits
#print axioms slice_lbits
#print axioms inserted_bit
#print axioms set_slice
#print axioms vector_update_subrange_lbits
#print axioms shiftl_lbits
#print axioms shiftr_lbits
end NiuePay.RuntimeMixed
