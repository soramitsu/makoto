import Makoto.Crc64

/-! The carry-less product is the XOR of shifted multiplicands selected by the
    multiplier's bits. The word projections in this model follow the native
    little-endian vector lane order. -/
namespace Makoto.Crc64Fold
open Makoto.Crc64

abbrev Wide := BitVec 128

private def selectBits {w : Nat} (basis : Nat → BitVec w) (x : Word) : Nat → BitVec w
  | 0 => 0
  | n+1 => if x.getLsbD n then selectBits basis x n ^^^ basis n else selectBits basis x n

private theorem select_bits_xor {w : Nat} (b : Nat → BitVec w) (x y : Word) (n : Nat) :
    selectBits b (x ^^^ y) n = selectBits b x n ^^^ selectBits b y n := by
  induction n with
  | zero => simp [selectBits]
  | succ n ih =>
    simp only [selectBits, BitVec.getLsbD_xor, ih]
    have cancel (a b c : BitVec w) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := calc
      _ = (a ^^^ b) ^^^ (c ^^^ c) := by ac_rfl
      _ = _ := by simp
    cases x.getLsbD n <;> cases y.getLsbD n <;> simp [cancel] <;> ac_rfl

private theorem image_bit (x : Word) (j n : Nat) (hj : j < 64) (hn : n ≤ 64) :
    (selectBits (BitVec.twoPow 64) x n).getLsbD j = (decide (j < n) && x.getLsbD j) := by
  induction n with
  | zero => simp [selectBits]
  | succ n ih =>
    have h : n < 64 := by omega
    have prev := ih (by omega)
    by_cases eq : n = j
    · subst j
      cases e : x.getLsbD n <;>
        simp only [selectBits, e, Bool.false_eq_true, if_false, if_true, BitVec.getLsbD_xor,
          BitVec.getLsbD_twoPow, prev, Nat.lt_irrefl, Nat.lt_succ_self, h,
          decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_xor]
    · have cmp : (j < n + 1) ↔ j < n := by omega
      cases e : x.getLsbD n <;>
        simp only [selectBits, e, Bool.false_eq_true, if_false, if_true, BitVec.getLsbD_xor,
          BitVec.getLsbD_twoPow, prev, h, eq, cmp, decide_true, decide_false, Bool.true_and,
          Bool.xor_false]

private theorem reconstruct (x : Word) : selectBits (BitVec.twoPow 64) x 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [image_bit x j 64 hj (by decide)]
  simp [hj]

/-- Two XOR-linear maps agree on every 64-bit word if they agree on its 64 basis bits. -/
theorem linear_ext {w : Nat} (f g : Word → BitVec w)
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y) (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (bits : ∀ i : Fin 64, f (BitVec.twoPow 64 i) = g (BitVec.twoPow 64 i)) (x : Word) :
    f x = g x := by
  have z (h : Word → BitVec w) (hl : ∀ a b, h (a ^^^ b) = h a ^^^ h b) :
      h 0 = 0 := by simpa [Word] using hl 0 0
  have partialEq (n : Nat) (hn : n ≤ 64) :
      f (selectBits (BitVec.twoPow 64) x n) = g (selectBits (BitVec.twoPow 64) x n) := by
    induction n with
    | zero => exact (z f hf).trans (z g hg).symm
    | succ n ih =>
      have prev := ih (by omega)
      simp only [selectBits]
      split
      · rw [hf, hg, prev, bits ⟨n, by omega⟩]
      · exact prev
  simpa only [reconstruct] using partialEq 64 (by decide)

/-- The 128-bit polynomial product of the selected 64-bit operands. -/
def clmul (x k : Word) : Wide := selectBits (fun i => k.setWidth 128 <<< i) x 64

private theorem select_single {w : Nat} (b : Nat → BitVec w) (i : Fin 64) (n : Nat) :
    selectBits b (BitVec.twoPow 64 i) n = if i.val < n then b i else 0 := by
  induction n with
  | zero => simp [selectBits]
  | succ n ih =>
    by_cases eq : i.val = n
    · subst n
      simp only [selectBits, BitVec.getLsbD_twoPow, i.isLt, decide_true, Bool.true_and,
        if_true, ih, Nat.lt_irrefl, if_false, Nat.lt_succ_self]
      exact BitVec.zero_xor
    · have cmp : i.val < n+1 ↔ i.val < n := by omega
      simp only [selectBits, BitVec.getLsbD_twoPow, i.isLt, eq, decide_true,
        decide_false, Bool.true_and, Bool.false_eq_true, if_false, ih, cmp]

/-- A carry-less product with a single set bit shifts its other operand. -/
theorem clmul_basis (i : Fin 64) (k : Word) :
    clmul (BitVec.twoPow 64 i) k = k.setWidth 128 <<< i.val := by
  rw [clmul, select_single]
  simp only [i.isLt, if_true]

/-- Carry-less multiplication distributes over XOR in its first operand. -/
theorem clmul_xor (x y k : Word) :
    clmul (x ^^^ y) k = clmul x k ^^^ clmul y k := select_bits_xor _ x y 64

def lo (x : Wide) : Word := x.setWidth 64
def hi (x : Wide) : Word := x.extractLsb' 64 64

private theorem lo_xor (x y : Wide) : lo (x ^^^ y) = lo x ^^^ lo y := by simp [lo]
private theorem hi_xor (x y : Wide) : hi (x ^^^ y) = hi x ^^^ hi y := by
  exact BitVec.extractLsb'_xor

/-- Low 64 bits of the reflected Barrett reciprocal. -/
def reciprocal : Word := 0x9c3e466c172963d5

/-- Reflected polynomial factor for the second Barrett multiplication. -/
def reductionPolynomial : Word := 0x92d8af2baf0e1e85

/-- Coefficient that folds two words to the final Barrett operand. -/
def foldToWord : Word := 0xdabe95afc7875f40

/-- The low-word component of the Barrett reduction, including the implicit
    leading term of the reflected polynomial. -/
def barrettLow (x : Word) : Word :=
  let q := lo (clmul x reciprocal)
  q ^^^ hi (clmul q reductionPolynomial)

private theorem barrettLow_xor (x y : Word) :
    barrettLow (x ^^^ y) = barrettLow x ^^^ barrettLow y := by
  simp only [barrettLow, clmul_xor, lo_xor, hi_xor]
  ac_rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem barrett_basis : ∀ i : Fin 64,
    barrettLow (BitVec.twoPow 64 i) = advance 64 (BitVec.twoPow 64 i) := by decide +kernel

/-- Two polynomial multiplies implement the same map on every input register
    as advancing the wire recurrence by 64 bits. -/
theorem barrett_correct (x : Wide) :
    hi x ^^^ barrettLow (lo x) = hi x ^^^ advance 64 (lo x) := by
  rw [linear_ext _ _ barrettLow_xor (advance_xor 64) barrett_basis (lo x)]

/-- The serial CRC denoted by a 128-bit lane: consume its low then high word. -/
def laneRemainder (l h : Word) : Word := advance 128 l ^^^ advance 64 h

/-- Reduce the final 128-bit lane to 64 bits with one fold and Barrett reduction. -/
def finish (l h : Word) : Word :=
  let v := clmul l foldToWord
  hi v ^^^ barrettLow (lo v ^^^ h)

private def reducedProduct (x : Word) : Word :=
  let v := clmul x foldToWord
  hi v ^^^ barrettLow (lo v)

private theorem reducedProduct_xor (x y : Word) :
    reducedProduct (x ^^^ y) = reducedProduct x ^^^ reducedProduct y := by
  simp only [reducedProduct, clmul_xor, hi_xor, lo_xor, barrettLow_xor]
  ac_rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem product_basis : ∀ i : Fin 64,
    reducedProduct (BitVec.twoPow 64 i) = advance 128 (BitVec.twoPow 64 i) := by decide +kernel

/-- The accelerator's final fold and Barrett reduction return the serial CRC of
    any pair of 64-bit input words, in their original order. -/
theorem finish_correct (l h : Word) : finish l h = laneRemainder l h := by
  have a := linear_ext _ _ reducedProduct_xor (advance_xor 128) product_basis l
  have b := linear_ext _ _ barrettLow_xor (advance_xor 64) barrett_basis h
  calc
    _ = reducedProduct l ^^^ barrettLow h := by
      simp only [finish, reducedProduct, barrettLow_xor, BitVec.xor_assoc]
    _ = _ := by simp only [a, b, laneRemainder]

/-- When eight bytes remain, the second fold absorbs the little-endian word
    before the Barrett reduction. This agrees with resuming the serial CRC. -/
theorem append_word_correct (l h x : Word) :
    finish l (h ^^^ x) = advance 64 ((h ^^^ barrettLow l) ^^^ x) := by
  have reg := linear_ext _ _ barrettLow_xor (advance_xor 64) barrett_basis l
  have twice : advance 128 l = advance 64 (advance 64 l) := advance_add 64 64 l
  rw [finish_correct, reg]
  simp only [laneRemainder, advance_xor, twice]
  ac_rfl

/-- One 128-bit folding step on the low and high halves of an accumulator. -/
def fold (l h kl kh : Word) : Wide := clmul l kl ^^^ clmul h kh

private def productRemainder (x k : Word) : Word :=
  let v := clmul x k
  laneRemainder (lo v) (hi v)

private theorem productRemainder_xor (x y k : Word) :
    productRemainder (x ^^^ y) k = productRemainder x k ^^^ productRemainder y k := by
  simp only [productRemainder, laneRemainder, clmul_xor, lo_xor, hi_xor, advance_xor]
  ac_rfl

/-- The required low and high single-bit images for a constant pair. -/
def correctImages (n : Nat) (kl kh : Word) : Prop :=
  ∀ i : Fin 64, let b := BitVec.twoPow 64 i
    productRemainder b kl = advance n (advance 128 b) ∧
    productRemainder b kh = advance n (advance 64 b)

/-- Single-bit checks suffice for the two carry-less products on every lane. -/
theorem fold_correct {n : Nat} {kl kh : Word} (ok : correctImages n kl kh) (l h : Word) :
    let v := fold l h kl kh
    laneRemainder (lo v) (hi v) = advance n (laneRemainder l h) := by
  have linear (k : Nat) (x y : Word) :
      advance n (advance k (x ^^^ y)) = advance n (advance k x) ^^^ advance n (advance k y) := by
    simp only [advance_xor]
  have a := linear_ext (fun x => productRemainder x kl) (fun x => advance n (advance 128 x))
    (fun x y => productRemainder_xor x y kl) (linear 128) (fun i => (ok i).1) l
  have b := linear_ext (fun x => productRemainder x kh) (fun x => advance n (advance 64 x))
    (fun x y => productRemainder_xor x y kh) (linear 64) (fun i => (ok i).2) h
  simp only [productRemainder, laneRemainder] at a b
  simp only [fold, lo_xor, hi_xor, laneRemainder, advance_xor]
  rw [← a, ← b]
  ac_rfl

private theorem basis_unit : ∀ i : Fin 64, advance i (BitVec.twoPow 64 i) = 1 := by
  decide +kernel

private theorem advance_power (n : Nat) (i : Fin 64) (h : i.val ≤ n) :
    advance n (BitVec.twoPow 64 i) = advance (n - i) 1 := by
  rw [← basis_unit i, ← advance_add]
  congr 1
  omega

private def basisRemainder (k : Word) (i : Fin 64) : Word :=
  let p := k.setWidth 128 <<< i.val
  laneRemainder (lo p) (hi p)

private theorem basisRemainder_xor (i : Fin 64) (x y : Word) :
    basisRemainder (x ^^^ y) i = basisRemainder x i ^^^ basisRemainder y i := by
  simp only [basisRemainder, BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib,
    laneRemainder, lo_xor, hi_xor, advance_xor]
  ac_rfl

private def shiftOne (i j : Fin 64) : Wide := (BitVec.twoPow 64 j).setWidth 128 <<< i.val

private theorem shift_parts : ∀ i j : Fin 64,
    let e := i.val + j.val
    lo (shiftOne i j) = (if e < 64 then BitVec.twoPow 64 e else 0#64) ∧
    hi (shiftOne i j) = (if e < 64 then 0#64 else BitVec.twoPow 64 (e - 64)) := by
  intro i j
  have hi₁ := i.isLt
  have hj₁ := j.isLt
  dsimp only
  split <;> constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk
  all_goals
    simp only [lo, hi, shiftOne, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_twoPow, BitVec.getLsbD_zero]
    grind


private theorem basisRemainder_power (i j : Fin 64) :
    basisRemainder (BitVec.twoPow 64 j) i = advance (128-i) (BitVec.twoPow 64 j) := by
  change advance 128 (lo (shiftOne i j)) ^^^ advance 64 (hi (shiftOne i j)) = _
  obtain ⟨hl,hh⟩ := shift_parts i j
  rw [hl, hh, advance_power (128-i) j (by have := i.isLt; have := j.isLt; omega)]
  have zero (n : Nat) : advance n 0#64 = 0#64 := by
    simpa [Word] using advance_xor n 0#64 0#64
  by_cases sum : i.val + j.val < 64
  · simp only [sum, if_true, zero, Word, BitVec.xor_zero]
    let k : Fin 64 := ⟨i.val + j.val, sum⟩
    calc
      _ = advance (128 - k) 1 := advance_power 128 k (by have := k.isLt; omega)
      _ = _ := by congr 1; dsimp [k]; omega
  · simp only [sum, if_false, zero, Word, BitVec.zero_xor]
    let k : Fin 64 := ⟨i.val + j.val - 64, by have := i.isLt; have := j.isLt; omega⟩
    calc
      _ = advance (64 - k) 1 := advance_power 64 k (by have := k.isLt; omega)
      _ = _ := by congr 1; dsimp [k]; have := i.isLt; have := j.isLt; omega

/-- Injecting a coefficient at bit i of an otherwise-zero lane places the
    same polynomial i positions later in the stream. -/
theorem shifted_remainder (k : Word) (i : Fin 64) :
    productRemainder (BitVec.twoPow 64 i) k = advance (128 - i) k := by
  simp only [productRemainder, clmul_basis]
  exact linear_ext (fun x => basisRemainder x i) (advance (128-i))
    (basisRemainder_xor i) (advance_xor _) (basisRemainder_power i) k

private theorem pair_images {w : Nat} {kl kh : Word} (used : (w, kl, kh) ∈ hardwarePairs) :
    correctImages (128 * w) kl kh := by
  have positive : hardwarePairs.all (fun p => decide (0 < p.1)) = true := by decide
  have pos : 0 < w := of_decide_eq_true (List.all_eq_true.mp positive _ used)
  have coeff := List.all_eq_true.mp hardware_coefficients _ used
  change ((kl == advance (128*w) 1) && (kh == advance (128*w-64) 1)) = true at coeff
  simp only [Bool.and_eq_true, beq_iff_eq] at coeff
  intro i
  have hi := i.isLt
  constructor
  · rw [shifted_remainder, coeff.1, advance_power 128 i (by omega), ← advance_add, ← advance_add]
    congr 1
    omega
  · rw [shifted_remainder, coeff.2, advance_power 64 i (by omega), ← advance_add, ← advance_add]
    congr 1
    omega

/-- Every distance selected by the Arm64 and x86 carry-less multiply kernels
    advances the sequential lane checksum by exactly that many 128-bit blocks. -/
theorem hardware_fold_correct {w : Nat} {kl kh : Word} (used : (w, kl, kh) ∈ hardwarePairs)
    (l h : Word) : let v := fold l h kl kh
    laneRemainder (lo v) (hi v) = advance (128 * w) (laneRemainder l h) := by
  exact fold_correct (pair_images used) l h

/-- Incorporating the next block of input XORs its remainder into the advanced
    lane. This is the native fold-and-load update for all supported distances. -/
theorem fold_load_correct {w : Nat} {kl kh : Word} (used : (w, kl, kh) ∈ hardwarePairs)
    (l h : Word) (input : Wide) :
    let v := fold l h kl kh ^^^ input
    laneRemainder (lo v) (hi v) =
      advance (128 * w) (laneRemainder l h) ^^^ laneRemainder (lo input) (hi input) := by
  have xorLaw (a b : Wide) : laneRemainder (lo (a ^^^ b)) (hi (a ^^^ b)) =
      laneRemainder (lo a) (hi a) ^^^ laneRemainder (lo b) (hi b) := by
    simp only [laneRemainder, lo_xor, hi_xor, advance_xor]
    ac_rfl
  exact (xorLaw _ input).trans (congrArg (· ^^^ laneRemainder (lo input) (hi input))
    (hardware_fold_correct used l h))

/-- Consume a byte in reflected order, keeping the unfinalized register. -/
def byteUpdate (state : Word) (byte : BitVec 8) : Word :=
  advance 8 (state ^^^ byte.setWidth 64)

/-- The checksum may consume an existing prefix then a copied suffix.
    Only the result of the second update receives the final complement. -/
theorem prefix_copy (pre suffix : List (BitVec 8)) :
    ~~~(suffix.foldl byteUpdate (pre.foldl byteUpdate (~~~(0 : Word)))) =
    ~~~((pre ++ suffix).foldl byteUpdate (~~~(0 : Word))) := by
  rw [List.foldl_append]

private theorem shifted_bits (x : Word) (n d i : Nat) :
    (advance n (x <<< (d + n))).getLsbD i =
      (decide (n + i < 64) && !decide (i < d) && x.getLsbD (i - d)) := by
  induction n generalizing d i with
  | zero => simp [advance, BitVec.getLsbD_shiftLeft]
  | succ n ih =>
    rw [show d + n.succ = d + 1 + n by omega, advance, bitStep]
    have zero := ih (d + 1) 0
    simp at zero
    have cancel (a : Word) : a ^^^ 0 = a := by simp
    rw [if_neg (by simp [zero]), cancel, BitVec.getLsbD_ushiftRight, ih]
    simp only [show n + (1 + i) = n.succ + i by omega, show (1 + i < d + 1) ↔ (i < d) by omega,
      show 1 + i - (d + 1) = i - d by omega]

/-- Pack the first byte in the low eight bits. Consecutive fields are disjoint. -/
def little : List (BitVec 8) → Word
  | [] => 0
  | b :: bs => b.setWidth 64 ^^^ (little bs <<< 8)

private theorem little_high (bs : List (BitVec 8)) (i : Nat) (h : 8 * bs.length ≤ i) :
    (little bs).getLsbD i = false := by
  induction bs generalizing i with
  | nil => simp [little]
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [little, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge b i (by omega), ih (i - 8) (by omega)]
    simp

/-- Up to eight bytes can be XORed with an arbitrary incoming register before
    advancing it, including when an earlier segment supplied the register. -/
theorem seeded_word (bs : List (BitVec 8)) (h : bs.length ≤ 8) (s : Word) :
    bs.foldl byteUpdate s = advance (8 * bs.length) (s ^^^ little bs) := by
  induction bs generalizing s with
  | nil => simp [little, advance]
  | cons b bs ih =>
    simp only [List.length_cons] at h ⊢
    have rest : advance 8 (little bs <<< (8 : Nat)) = little bs := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rw [show (8 : Nat) = 0 + 8 from rfl, shifted_bits]
      by_cases fits : 8 + i < 64
      · simp [fits]
      · simp [fits, little_high bs i (by omega)]
    rw [List.foldl_cons, ih (by omega), little, ← BitVec.xor_assoc,
      show 8 * (bs.length + 1) = 8 + 8 * bs.length by omega, advance_add,
      advance_xor 8, rest]
    rfl

/-- The first full hardware lane consumes the prefix register in its low
    word and preserves the high word of the input. -/
theorem seeded_lane (low high : List (BitVec 8)) (hl : low.length = 8)
    (hh : high.length = 8) (s : Word) :
    (low ++ high).foldl byteUpdate s = laneRemainder (little low ^^^ s) (little high) := by
  rw [List.foldl_append, seeded_word high (by omega), seeded_word low (by omega),
    hl, hh, advance_xor, BitVec.xor_comm s, ← advance_add]
  rfl

-- Zero bits below a short first lane advance back out before the first
-- message bit. This projection retains exactly the low k bits of the input.
private def lowBits (x : Word) (k : Nat) : Word := advance (64 - k) (x <<< (64 - k))

private theorem lowBits_get (x : Word) (k i : Nat) (hk : k ≤ 64) :
    (lowBits x k).getLsbD i = (decide (i < k) && x.getLsbD i) := by
  have h := shifted_bits x (64 - k) 0 i
  simpa [lowBits, show (64 - k + i < 64) ↔ (i < k) by omega] using h

private theorem shifted_word (x : Word) (k : Nat) (hk : k ≤ 64) :
    advance 64 (x <<< (64 - k)) ^^^ (x >>> k) = advance k x := by
  have splitWord : lowBits x k ^^^ ((x >>> k) <<< k) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, lowBits_get x k i hk, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    by_cases h : i < k
    · simp [h]
    · simp [h, hi, show k + (i - k) = i by omega]
  have upper : advance k ((x >>> k) <<< k) = x >>> k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    have h := shifted_bits (x >>> k) k 0 i
    by_cases bound : k + i < 64
    · simpa [bound] using h
    · simpa [bound, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_of_ge x (k + i) (by omega)] using h
  have lower : advance k (lowBits x k) = advance 64 (x <<< (64 - k)) := by
    rw [lowBits, ← advance_add, show 64 - k + k = 64 by omega]
  have h := congrArg (advance k) splitWord
  rwa [advance_xor, upper, lower] at h

private theorem little_append_low (a b : List (BitVec 8)) (i : Nat) (hi : i < 8 * a.length) :
    (little (a ++ b)).getLsbD i = (little a).getLsbD i := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.length_cons] at hi
    simp only [List.cons_append, little, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
    by_cases h : i < 8
    · simp [h]
    · rw [ih (i - 8) (by omega)]

/-- A short first lane consumes eight low bytes and at most seven high bytes.
    The remaining bytes of the full load belong to the next lane. Shifting
    removes them while preserving the serial checksum for any prefix state. -/
theorem partial_lane (low high extra : List (BitVec 8)) (s : Word)
    (hl : low.length = 8) (hh : high.length < 8) :
    let k := 8 * high.length
    let x := little low ^^^ s
    let y := little (high ++ extra)
    laneRemainder (x <<< (64 - k)) ((y <<< (64 - k)) ^^^ (x >>> k)) =
      (low ++ high).foldl byteUpdate s := by
  dsimp only
  let k := 8 * high.length
  have hk : k ≤ 64 := by unfold k; omega
  have keep : lowBits (little (high ++ extra)) k = little high := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [lowBits_get _ k i hk]
    by_cases h : i < k
    · simp [h, little_append_low high extra i h]
    · simp [h, little_high high i (Nat.le_of_not_gt h)]
  have upper : advance 64 (little (high ++ extra) <<< (64 - k)) = advance k (little high) := by
    conv => rhs; rw [← keep, lowBits, ← advance_add, show 64 - k + k = 64 by omega]
  rw [List.foldl_append, seeded_word high (by omega), seeded_word low (by omega),
    hl, BitVec.xor_comm s, advance_xor k, laneRemainder, advance_xor, upper]
  have shift := congrArg (advance 64) (shifted_word (little low ^^^ s) k hk)
  rw [advance_xor, ← advance_add, ← advance_add k 64, Nat.add_comm k 64, advance_add 64 k] at shift
  change advance (64 + 64) ((little low ^^^ s) <<< (64 - k)) ^^^
      (advance k (little high) ^^^ advance 64 ((little low ^^^ s) >>> k)) =
      advance k (advance 64 (little low ^^^ s)) ^^^ advance k (little high)
  rw [← shift]
  ac_rfl

/-- C handles a full word shift separately to keep every shift count below
    the machine word width. Both branches produce the same mathematical lane. -/
theorem partial_shift (x y : Word) (bytes : Nat) (h : bytes < 8) :
    let shift := (16 - (8 + bytes)) * 8
    (shift ≠ 64 → shift < 64 ∧ 64 - shift < 64) ∧
    (if shift = 64 then ((0 : Word), x) else
       (x <<< shift, (y <<< shift) ^^^ (x >>> (64 - shift)))) =
      (x <<< (64 - 8 * bytes), (y <<< (64 - 8 * bytes)) ^^^ (x >>> (8 * bytes))) := by
  dsimp only
  constructor
  · omega
  split
  · have : bytes = 0 := by omega
    subst bytes
    simp [Word]
  · rw [show (16 - (8 + bytes)) * 8 = 64 - 8 * bytes by omega,
      show 64 - (64 - 8 * bytes) = 8 * bytes by omega]

/-- Selecting a short first lane when the remainder is at least eight
    leaves at most seven bytes after all complete lanes, for any grouping. -/
theorem partial_tail_bound (n groups : Nat) (hn : 16 ≤ n) :
    let head := if n % 16 ≥ 8 then n % 16 else 16
    8 ≤ head ∧ head ≤ 16 ∧
      (16 * groups ≤ n - head → n - head - 16 * groups < 16 →
       n - head - 16 * groups < 8) := by
  dsimp only
  split <;> omega

private theorem appendLittle (a b : List (BitVec 8)) :
    little (a ++ b) = little a ^^^ (little b <<< (8 * a.length)) := by
  induction a with
  | nil => simp [little]
  | cons x xs ih =>
    simp only [List.cons_append,little,List.length_cons,ih,BitVec.shiftLeft_xor_distrib]
    rw [show 8*(xs.length+1) = 8*xs.length+8 by omega,BitVec.shiftLeft_add]
    ac_rfl

private theorem dropLowWord (a b : List (BitVec 8)) (bound : a.length+b.length=8) :
    little (a++b) >>> (8*a.length) = little b := by
  rw [appendLittle, BitVec.ushiftRight_xor_distrib]
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, little_high a _ (by omega),
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases fit : 8*a.length+i < 64
  · simp [fit]
  · simp [fit, little_high b i (by omega)]

/-- The final eight bytes may overlap the first unaligned word. Their seed
    bits occupy precisely the shared byte positions. The padded hardware lane
    has the same CRC as the original byte stream, for every incoming state. -/
theorem overlap_finish (a b tail : List (BitVec 8)) (s : Word)
    (first : a.length + b.length = 8) (last : tail.length = a.length) (short : tail.length < 8) :
    finish ((little (a ++ b) ^^^ s) <<< (64-8*tail.length))
           (little (b ++ tail) ^^^ (s >>> (8*tail.length))) =
      ((a ++ b) ++ tail).foldl byteUpdate s := by
  rw [finish_correct, ← partial_lane (a++b) tail [] s (by simpa using first) short]
  congr 1
  simp only [List.append_nil,BitVec.ushiftRight_xor_distrib,last,dropLowWord a b first,
    appendLittle b tail, show 8*b.length = 64-8*a.length by omega]
  ac_rfl

end Makoto.Crc64Fold
