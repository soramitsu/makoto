import Std

/-! Unsigned and signed quotient and remainder in the C text of
toolchain/cgen/fragments.c. The model uses natural numbers, literal
unsigned casts, and modular products and corrections.
It covers the word path, the quotient-zero/one test, all three
divisor widths, and both prefix lengths of the normalized loop.
For signed inputs the fault predicate excludes zero and MIN / -1.
Checked values agree with truncating Int.tdiv and Int.tmod.
The source-to-model correspondence remains a separate review. -/
namespace Makoto.WideDivision

-- The five normalization steps record the product of the left shifts.
-- The second component divides 2^32, so the corresponding right shift
-- of the original divisor can be recovered without rounding.
def step (bits : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1 < 2^(64 - bits) then (p.1 * 2^bits, p.2 * 2^bits) else p

def normalize (w : Nat) := step 1 (step 2 (step 4 (step 8 (step 16 (w, 1)))))

private def window (w low factor : Nat) (p : Nat × Nat) : Prop :=
  low ≤ p.1 ∧ p.1 < 2^64 ∧ p.1 = w * p.2 ∧ p.2 ∣ factor

private theorem advance {w low factor bits : Nat} {p : Nat × Nat}
    (h : window w low factor p) (raise : low * 2^bits = 2^(64-bits))
    (cap : 2^(64-bits) * 2^bits = 2^64) :
    window w (2^(64-bits)) (factor * 2^bits) (step bits p) := by
  obtain ⟨lo, hi, eq, dv⟩ := h
  unfold step
  split
  next small =>
    exact ⟨Nat.le_trans (Nat.le_of_eq raise.symm) (Nat.mul_le_mul_right _ lo),
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide))) (Nat.le_of_eq cap),
      (congrArg (· * 2^bits) eq).trans (Nat.mul_assoc _ _ _), Nat.mul_dvd_mul_right dv _⟩
  next large =>
    exact ⟨Nat.le_of_not_lt large, hi, eq, Nat.dvd_mul_right_of_dvd dv _⟩

theorem normalization {d b : Nat} (hb : 0 < b) (lo : 2^32 ≤ d / b) (hi : d / b < 2^64) :
    let p := normalize (d / b)
    let scale := b * (2^32 / p.2)
    0 < scale ∧ 2^31 ≤ p.1 / 2^32 ∧ p.1 / 2^32 < 2^32 ∧
      p.1 / 2^32 = d / scale := by
  have start : window (d/b) (2^32) 1 (d/b, 1) := ⟨lo, hi, (Nat.mul_one _).symm, Nat.dvd_refl _⟩
  have a := advance (bits := 16) start (by decide) (by decide)
  have b8 := advance (bits := 8) a (by decide) (by decide)
  have c := advance (bits := 4) b8 (by decide) (by decide)
  have e := advance (bits := 2) c (by decide) (by decide)
  let p := normalize (d/b)
  have result : window (d/b) (2^63) (2^31) p := advance (bits := 1) e (by decide) (by decide)
  obtain ⟨l, u, eq, dv⟩ := result
  have dv' : p.2 ∣ 2^32 := Nat.dvd_trans dv ⟨2, rfl⟩
  have hp := Nat.pos_of_dvd_of_pos dv' (by decide)
  have hz := Nat.div_pos (Nat.le_of_dvd (by decide) dv') hp
  refine ⟨Nat.mul_pos hb hz, ?_, ?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le (by decide : 0 < 2^32)).mpr l
  · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^32)).mpr u
  · change p.1 / 2^32 = d / (b * (2^32 / p.2))
    rw [eq, ← Nat.div_div_eq_div_mul]
    have h := Nat.mul_div_mul_right (d/b) (2^32 / p.2) hp
    rw [Nat.div_mul_cancel dv'] at h
    exact h

-- Dropping the same low bits of dividend and divisor can only overestimate.
-- If the true quotient fits in k times the retained divisor, the error is ≤ k.
theorem estimate {n d b k : Nat} (hd : 0 < d) (hb : 0 < b)
    (ht : 0 < d / b) (limit : n / d < k * (d / b)) :
    n / d ≤ n / b / (d / b) ∧ n / b / (d / b) ≤ n / d + k := by
  constructor
  · rw [Nat.le_div_iff_mul_le ht, Nat.le_div_iff_mul_le hb, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) (Nat.div_mul_le_self n d)
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul ht, Nat.div_lt_iff_lt_mul hb]
    calc
      n < (n / d + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.lt_div_mul_add hd
      _ < (n / d + 1) * ((d / b + 1) * b) := by
        apply Nat.mul_lt_mul_of_pos_left _ (Nat.zero_lt_succ _)
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.lt_div_mul_add hb
      _ ≤ (n / d + k).succ * (d / b) * b := by
        rw [← Nat.mul_assoc]
        apply Nat.mul_le_mul_right
        rw [show (n / d + k).succ = n / d + 1 + k by omega,
            Nat.add_mul (n / d + 1) k, Nat.mul_add, Nat.mul_one]
        omega

-- C wraps both the trial product and subtraction in 128 bits.
def residual (n d e : Nat) := (2^128 + n - (e * d) % 2^128) % 2^128

def decrement (x : Nat) := (2^64 + x - 1) % 2^64

private theorem decrement_succ {x : Nat} (small : x < 2^64) : decrement (x+1) = x := by
  rw [decrement, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_mod, Nat.mod_self, Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt small]

def correct (d : Nat) (p : Nat × Nat) : Nat × Nat :=
  if 2^127 ≤ p.2 then (decrement p.1, (p.2 + d) % 2^128) else p

private theorem wrap {r : Nat} (h : r < 2^128) : (2^128 + r) % 2^128 = r := by
  rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h]

private theorem exactResidual {n d : Nat} (small : d < 2^128) (hd : 0 < d) :
    residual n d (n/d) = n%d ∧
    residual n d (n/d + 1) = 2^128 + n%d - d ∧
    (2^128 + n%d - d + d) % 2^128 = n%d := by
  have eq := Nat.div_add_mod n d
  rw [Nat.mul_comm] at eq
  have rem := Nat.mod_lt n hd
  refine ⟨?_, ?_, ?_⟩
  · unfold residual
    omega
  · rw [residual, Nat.add_mul, Nat.one_mul]
    omega
  · rw [show 2^128 + n%d - d + d = 2^128 + n%d by omega, wrap (by omega)]

-- At each digit, r < d before appending the next 32 bits. Thus the
-- new dividend is below d * 2^32 and fits in the unsigned carrier.
theorem digit {n d b : Nat} (hd : 0 < d) (hb : 0 < b) (small : d < 2^96)
    (fits : n < 2^32 * d) (normalized : 2^31 ≤ d / b) (top : d / b < 2^32) :
    let e := n / b / (d / b)
    n / b < 2^64 ∧ e < 2^64 ∧ n / d < 2^32 ∧
      correct d (correct d (e, residual n d e)) = (n / d, n % d) := by
  have q := (Nat.div_lt_iff_lt_mul hd).mpr fits
  have ⟨lo, hi⟩ := estimate (n := n) (k := 2) hd hb (by omega) (by omega)
  have word : n / b < 2^64 := by
    have window := (Nat.div_lt_iff_lt_mul hb).mp top
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    calc
      n < 2^32 * d := fits
      _ < 2^32 * (2^32 * b) := Nat.mul_lt_mul_of_pos_left window (by decide)
      _ = 2^64 * b := by rw [← Nat.mul_assoc]
  refine ⟨word, by omega, q, ?_⟩
  have rem := Nat.mod_lt n hd
  have eq := Nat.div_add_mod n d
  rw [Nat.mul_comm] at eq
  have cases : n / b / (d / b) = n / d ∨ n / b / (d / b) = n / d + 1 ∨
      n / b / (d / b) = n / d + 2 := by omega
  have ⟨zero, one, sum⟩ := exactResidual (n := n) (by omega : d < 2^128) hd
  have two : residual n d (n/d + 2) = 2^128 + n%d - 2*d := by
    rw [residual, Nat.add_mul]
    omega
  have carry : (2^128 + n%d - 2*d + d) % 2^128 = 2^128 + n%d - d := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have a : ¬ 2^127 ≤ n % d := by omega
  have b1 : 2^127 ≤ 2^128 + n%d - d := by omega
  have b2 : 2^127 ≤ 2^128 + n%d - 2*d := by omega
  have ok : correct d (n/d,n%d) = (n/d,n%d) := by
    unfold correct
    exact if_neg a
  have off1 : correct d (n/d + 1, 2^128 + n%d - d) = (n/d, n%d) := by
    simp only [correct, if_pos b1, sum, decrement_succ (show n/d < 2^64 by omega)]
  have off2 : correct d (n/d + 2, 2^128 + n%d - 2*d) = (n/d + 1, 2^128 + n%d - d) := by
    simp only [correct, if_pos b2, carry, decrement_succ (show n/d+1 < 2^64 by omega)]
  rcases cases with h|h|h
  · rw [h, zero, ok, ok]
  · rw [h, one, off1, ok]
  · rw [h, two, off2, off1]

-- For divisors of at least 97 bits, division of the top halves is
-- accurate to one. The quotient-zero and quotient-one cases already
-- returned, so d ≤ n / 2 and an underflowed residual is at least d.
theorem large {n d : Nat} (width : n < 2^128) (big : 2^96 ≤ d) (twice : 2*d ≤ n) :
    let e := n / 2^64 / (d / 2^64)
    let r := residual n d e
    (if r ≥ d then decrement e else e) = n / d := by
  dsimp only
  have hd : 0 < d := by omega
  have q : n / d < 2^32 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  have ⟨lo, hi⟩ := estimate (n := n) (b := 2^64) (k := 1) hd (by decide) (by omega) (by omega)
  have rem := Nat.mod_lt n hd
  have ⟨zero, one, _⟩ := exactResidual (n := n) (by omega : d < 2^128) hd
  have cases : n / 2^64 / (d / 2^64) = n / d ∨ n / 2^64 / (d / 2^64) = n / d + 1 := by omega
  have a : ¬n % d ≥ d := by omega
  have b : 2^128 + n%d - d ≥ d := by omega
  rcases cases with h|h
  · rw [h, zero, if_neg a]
  · rw [h, one, if_pos b, decrement_succ (by omega)]

-- Appending one base-2^32 digit composes the corrected quotient and
-- remainder with the preceding prefix. This also covers the small-divisor
-- path where the digit division fits directly in a 64-bit word.
theorem appendDigit {n d a : Nat} (hd : 0 < d) (ha : a < 2^32) :
    let r := (n % d) * 2^32 + a
    r < 2^32 * d ∧
    (n * 2^32 + a) / d = (n / d) * 2^32 + r / d ∧
    (n * 2^32 + a) % d = r % d := by
  have hr := Nat.mod_lt n hd
  have eq := Nat.mod_add_div n d
  have split : n * 2^32 + a = n%d * 2^32 + a + d * (n/d * 2^32) := by
    have h := congrArg (fun x => x * 2^32) eq
    dsimp only at h
    rw [Nat.add_mul, Nat.mul_assoc d] at h
    rw [← h, Nat.add_right_comm]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm (2^32) d]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha (n%d * 2^32))
      (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (2^32) hr)
  · rw [split, Nat.add_mul_div_left _ _ hd, Nat.add_comm]
  · rw [split, Nat.add_mul_mod_self_left]

-- The remainder uses unsigned carrier arithmetic for either sign. If the
-- magnitude quotient is exact, the divisor sign cancels in the product.
private def sign (negative : Bool) (v : BitVec 128) := if negative then -v else v

theorem remainder (n d : Nat) (negN negD : Bool) :
    sign negN (BitVec.ofNat 128 n) -
      sign negD (BitVec.ofNat 128 d) * sign (negN != negD) (BitVec.ofNat 128 (n/d)) =
      sign negN (BitVec.ofNat 128 (n%d)) := by
  have unsigned : BitVec.ofNat 128 n -
      BitVec.ofNat 128 d * BitVec.ofNat 128 (n/d) = BitVec.ofNat 128 (n%d) := by
    rw [BitVec.sub_eq_iff_eq_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mod_add_div]
  cases negN <;> cases negD <;>
    simp [sign, BitVec.sub_neg, ← unsigned, BitVec.neg_sub]

-- The concrete normalization state carries the live 64-bit top and
-- the shift counter. Relate it to the multiplicative proof above.
def shiftStep (bits : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1 < 2^(64 - bits) then ((p.1 <<< bits) % 2^64, p.2 - bits) else p

def shifts (w s : Nat) :=
  shiftStep 1 (shiftStep 2 (shiftStep 4 (shiftStep 8 (shiftStep 16 (w,s)))))

private def sync (base left : Nat) (p q : Nat × Nat) : Prop :=
  p.1 = q.1 ∧ base + left < q.2 ∧ q.2 ≤ 64 ∧ p.2 * 2^(q.2-base) = 2^32

private theorem syncStep {base bits left : Nat} {p q : Nat × Nat}
    (h : sync base (bits + left) p q) (size : bits ≤ 64) :
    sync base left (step bits p) (shiftStep bits q) := by
  obtain ⟨same,lo,hi,product⟩ := h
  simp only [step,shiftStep,same]
  split
  next small =>
    have fit : q.1 * 2^bits < 2^64 := by
      have h := Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide : 0 < 2) (n := bits))
      rwa [← Nat.pow_add,Nat.sub_add_cancel size] at h
    refine ⟨?_, show base + left < q.2 - bits by omega, show q.2 - bits ≤ 64 by omega, ?_⟩
    · simp only [Nat.shiftLeft_eq,Nat.mod_eq_of_lt fit]
    · change p.2 * 2^bits * 2^(q.2 - bits - base) = 2^32
      rw [Nat.mul_assoc,← Nat.pow_add,show bits + (q.2 - bits - base) = q.2 - base by omega]
      exact product
  next => exact ⟨same, by omega, hi, product⟩

theorem shiftWindow {d base : Nat} (hb : base ≤ 32)
    (lo : 2^32 ≤ d / 2^base) (hi : d / 2^base < 2^64) :
    let v := shifts ((d / 2^base) % 2^64) (base + 32)
    base < v.2 ∧ v.2 ≤ 64 ∧ 2^31 ≤ v.1 / 2^32 ∧ v.1 / 2^32 < 2^32 ∧
      v.1 / 2^32 = d / 2^v.2 := by
  rw [Nat.mod_eq_of_lt hi]
  let w := d / 2^base
  have start : sync base 31 (w,1) (w,base + 32) :=
    ⟨rfl, Nat.lt_succ_self _, by dsimp only; omega, by dsimp only; rw [Nat.add_sub_cancel_left,Nat.one_mul]⟩
  have a := syncStep (bits := 16) (left := 15) start (by decide)
  have b := syncStep (bits := 8) (left := 7) a (by decide)
  have c := syncStep (bits := 4) (left := 3) b (by decide)
  have e := syncStep (bits := 2) (left := 1) c (by decide)
  let v := shifts w (base + 32)
  let p := normalize w
  have finish : sync base 0 p v := syncStep (bits := 1) (left := 0) e (by decide)
  obtain ⟨same,minShift,maxShift,product⟩ := finish
  have ⟨_,lower,upper,eq⟩ := normalization (Nat.pow_pos (by decide)) lo hi
  have pos : 0 < p.2 := Nat.pos_of_dvd_of_pos (show p.2 ∣ 2^32 from ⟨_,product.symm⟩) (by decide)
  have scale : 2^base * (2^32 / p.2) = 2^v.2 := by
    rw [← product,Nat.mul_div_cancel_left _ pos,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  change p.1 / 2^32 = d / (2^base * (2^32 / p.2)) at eq
  rw [scale] at eq
  refine ⟨minShift,maxShift,?_,?_,?_⟩
  · change 2^31 ≤ v.1 / 2^32
    rw [← same]
    exact lower
  · change v.1 / 2^32 < 2^32
    rw [← same]
    exact upper
  · change v.1 / 2^32 = d / 2^v.2
    rw [← same]
    exact eq

-- The low digit is exactly 32 bits, so the two inputs to OR never overlap.
def pack (width high low : Nat) := ((high <<< 32) ||| low) % 2^width

theorem packed {width h l : Nat} (lo : l < 2^32) (fits : h * 2^32 + l < 2^width) :
    pack width h l = h * 2^32 + l := by
  rw [pack,← Nat.shiftLeft_add_eq_or_of_lt lo,Nat.shiftLeft_eq,Nat.mod_eq_of_lt fits]

theorem digitsJoin (n : Nat) : n / 2^32 * 2^32 + n % 2^32 = n := by
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem highJoin (n : Nat) :
    n / 2^64 * 2^32 + n / 2^32 % 2^32 = n / 2^32 := by
  have h := digitsJoin (n / 2^32)
  rw [Nat.div_div_eq_div_mul] at h
  exact h

def smallPath (n d : Nat) : Nat :=
  let high := n / 2^64 % 2^64
  let divisor := d % 2^64
  let mid := pack 64 (high % divisor) (n / 2^32 % 2^32)
  let low := pack 64 (mid % divisor) (n % 2^32)
  pack 128 (pack 128 (high / divisor) (mid / divisor)) (low / divisor)

theorem smallPath_correct {n d : Nat} (hn : n < 2^128) (hd : 0 < d) (small : d < 2^32) :
    smallPath n d = n / d := by
  let mid := (n / 2^64 % d) * 2^32 + (n / 2^32 % 2^32)
  let low := (n / 2^32 % d) * 2^32 + (n % 2^32)
  have a := Nat.mod_lt (n / 2^32) (by decide : 0 < 2^32)
  have b := Nat.mod_lt n (by decide : 0 < 2^32)
  have h1 := highJoin n
  have h2 := digitsJoin n
  have ⟨fit1,q1,r1⟩ := appendDigit (n := n / 2^64) hd a
  have ⟨fit2,q2,_⟩ := appendDigit (n := n / 2^32) hd b
  rw [h1] at q1 r1
  rw [h2] at q2
  change mid < 2^32 * d at fit1
  change low < 2^32 * d at fit2
  have cap : 2^32 * d < 2^64 := Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 2^32)
  have one : pack 64 (n / 2^64 % d) (n / 2^32 % 2^32) = mid := packed a (Nat.lt_trans fit1 cap)
  have two : pack 64 (n / 2^32 % d) (n % 2^32) = low := packed b (Nat.lt_trans fit2 cap)
  have m : mid / d < 2^32 := (Nat.div_lt_iff_lt_mul hd).mpr fit1
  have l : low / d < 2^32 := (Nat.div_lt_iff_lt_mul hd).mpr fit2
  have q1fit : (n / 2^64 / d) * 2^32 + mid / d < 2^128 := by
    rw [← q1]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have q2fit : (n / 2^32 / d) * 2^32 + low / d < 2^128 := by
    rw [← q2]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  rw [smallPath,Nat.mod_eq_of_lt (show n / 2^64 < 2^64 by omega),
      Nat.mod_eq_of_lt (show d < 2^64 by omega),one,← r1,two,packed m q1fit,← q1,packed l q2fit,← q2]

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def prepare (high d : Nat) : Nat × Nat :=
  if d / 2^64 = 0 then (high / (d % 2^64),high % (d % 2^64)) else (0,high)

theorem prepare_correct {high d : Nat} (word : high < 2^64) :
    prepare (high % 2^64) d = (high / d, high % d) := by
  rw [prepare,Nat.mod_eq_of_lt word]
  split
  next h => rw [Nat.mod_eq_of_lt (show d < 2^64 by omega)]
  next h =>
    have lt : high < d := by omega
    rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

def divisorWindow (d : Nat) :=
  let s := if d / 2^64 = 0 then 32 else 64
  shifts ((d / 2^(s - 32)) % 2^64) s

private def Prepared (d : Nat) (v : Nat × Nat) : Prop :=
  0 < v.2 ∧ v.2 ≤ 64 ∧ 2^31 ≤ v.1 / 2^32 ∧ v.1 / 2^32 < 2^32 ∧
    v.1 / 2^32 = d / 2^v.2

private theorem windowReady {d : Nat} (lo : 2^32 ≤ d) (hi : d < 2^96) :
    Prepared d (divisorWindow d) := by
  simp only [divisorWindow]
  split
  next h =>
    exact shiftWindow (base := 0) (d := d) (by decide) (by simpa) (by simp; omega)
  next h =>
    obtain ⟨s,rest⟩ := shiftWindow (base := 32) (d := d) (by decide) (by omega) (by omega)
    exact ⟨Nat.lt_trans (by decide : 0 < 32) s, rest⟩

-- One reached iteration. p carries quotient and remainder of the prefix.
def consume (d : Nat) (v p : Nat × Nat) (a : Nat) : Nat × Nat :=
  let r := pack 128 p.2 a
  let e := ((r / 2^v.2) % 2^64) / (v.1 / 2^32)
  let z := correct d (correct d (e,residual r d e))
  (pack 128 p.1 z.1, z.2)

private theorem consume_correct {n d a : Nat} {v : Nat × Nat} (hd : 0 < d)
    (small : d < 2^96) (fit : n * 2^32 + a < 2^128) (lo : a < 2^32)
    (ready : Prepared d v) :
    consume d v (n / d,n % d) a = ((n * 2^32 + a) / d,(n * 2^32 + a) % d) := by
  obtain ⟨_,_,lower,upper,eq⟩ := ready
  rw [eq] at lower upper
  obtain ⟨fits,q,r⟩ := appendDigit (n := n) hd lo
  have cap : 2^32 * d < 2^128 := Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 2^32)
  obtain ⟨word,_,digitFit,result⟩ := digit hd (Nat.pow_pos (by decide)) small fits lower upper
  have qfit : (n / d) * 2^32 + (n % d * 2^32 + a) / d < 2^128 := by
    rw [← q]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fit
  simp only [consume,packed lo (Nat.lt_trans fits cap),Nat.mod_eq_of_lt word,eq,result,
    packed digitFit qfit,q,r]

def mediumPath (n d : Nat) : Nat × Nat :=
  let first := if n / 2^96 = 0 then 0 else 32
  let high := (n / 2^(first + 32)) % 2^64
  let p := prepare high d
  let v := divisorWindow d
  let middle := if 32 > first then p else consume d v p (n / 2^32 % 2^32)
  consume d v middle (n % 2^32)

theorem mediumPath_correct {n d : Nat} (hn : n < 2^128)
    (lo : 2^32 ≤ d) (hi : d < 2^96) : mediumPath n d = (n/d,n%d) := by
  have ready := windowReady lo hi
  have hd : 0 < d := by omega
  have last : consume d (divisorWindow d) (n / 2^32 / d,n / 2^32 % d) (n % 2^32) =
      (n/d,n%d) := by
    rw [consume_correct hd hi (by rw [digitsJoin]; exact hn)
      (Nat.mod_lt _ (by decide)) ready,digitsJoin]
  unfold mediumPath
  by_cases short : n / 2^96 = 0
  · simp only [if_pos short,show (0:Nat)+32 = 32 from rfl,if_pos (by decide : 32 > 0),
      prepare_correct (show n / 2^32 < 2^64 by omega)]
    exact last
  · have mid := consume_correct (n := n / 2^64) hd hi
      (a := n / 2^32 % 2^32) (by rw [highJoin]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)
      (Nat.mod_lt _ (by decide)) ready
    rw [highJoin] at mid
    simp only [if_neg short,show (32:Nat)+32 = 64 from rfl,if_neg (by decide : ¬32 > 32),
      prepare_correct (show n / 2^64 < 2^64 by omega),mid]
    exact last

-- Each branch corresponds to a return in mk_w_udiv. Right shifts
-- are divisions by powers of two. All narrow casts are explicit.
def udiv (n d : Nat) : Nat :=
  if d > n / 2 then if n ≥ d then 1 else 0
  else if d ≤ 2^32 - 1 then smallPath n d
  else if d / 2^96 ≠ 0 then
    let e := (n / 2^64 % 2^64) / (d / 2^64 % 2^64)
    if residual n d e ≥ d then decrement e else e
  else (mediumPath n d).1

theorem udiv_correct {n d : Nat} (hn : n < 2^128) (hd : 0 < d) :
    udiv n d = n / d := by
  unfold udiv
  split
  next quick =>
    split
    next good =>
      have lower := (Nat.le_div_iff_mul_le hd).mpr (show 1 * d ≤ n by omega)
      have upper := (Nat.div_lt_iff_lt_mul hd).mpr (show n < 2 * d by omega)
      omega
    next less => exact (Nat.div_eq_of_lt (by omega)).symm
  next other =>
    split
    next short => exact smallPath_correct hn hd (by omega)
    next wide =>
      split
      next big =>
        rw [Nat.mod_eq_of_lt (show n / 2^64 < 2^64 by omega),
            Nat.mod_eq_of_lt (show d / 2^64 < 2^64 by omega)]
        exact large hn (by omega) (by omega)
      next medium =>
        exact congrArg Prod.fst (mediumPath_correct hn (by omega) (by omega) (d := d))

-- Unsigned mk_w_div and mk_w_rem share the zero guard and word fast
-- path. For the remaining inputs rem subtracts the wrapped product.
def unsigned (n d : Nat) : Nat × Nat :=
  if d = 0 then (0,0)
  else if (n ||| d) / 2^64 = 0 then
    let a := n % 2^64
    let b := d % 2^64
    (a / b,a % b)
  else
    let q := udiv n d
    (q,residual n d q)

theorem unsigned_correct {n d : Nat} (hn : n < 2^128) (hd : d < 2^128) :
    unsigned n d = if d = 0 then (0,0) else (n/d,n%d) := by
  unfold unsigned
  by_cases zero : d = 0
  · simp only [if_pos zero]
  simp only [if_neg zero]
  have nonzero : 0 < d := Nat.pos_of_ne_zero zero
  split
  next word =>
    have a : n ≤ (n ||| d) := Nat.left_le_or
    have b : d ≤ (n ||| d) := Nat.right_le_or
    rw [Nat.mod_eq_of_lt (show n < 2^64 by omega),Nat.mod_eq_of_lt (show d < 2^64 by omega)]
  next wide =>
    rw [udiv_correct hn nonzero,(exactResidual (n := n) hd nonzero).1]

-- Connect the magnitude computation to the two's-complement remainder
-- identity above. This statement assumes the input signs and magnitudes.
theorem computedRemainder {n d : Nat} (hn : n < 2^128) (hd : 0 < d) (negN negD : Bool) :
    sign negN (BitVec.ofNat 128 n) -
      sign negD (BitVec.ofNat 128 d) * sign (negN != negD) (BitVec.ofNat 128 (udiv n d)) =
      sign negN (BitVec.ofNat 128 (n%d)) := by
  rw [udiv_correct hn hd]
  exact remainder n d negN negD

-- Signed operands use the same 128-bit carrier as the unsigned helper.
-- The high bit controls negation even for MIN, whose magnitude is 2^127.
def negative (x : BitVec 128) : Bool := decide (x.toNat / 2^127 ≠ 0)

def magnitude (x : BitVec 128) : BitVec 128 := if negative x then -x else x

def signedQuotient (a b : BitVec 128) : BitVec 128 :=
  let q := BitVec.ofNat 128 (udiv (magnitude a).toNat (magnitude b).toNat)
  if negative a != negative b then -q else q

def signed (a b : BitVec 128) : BitVec 128 × BitVec 128 :=
  if b = 0 then (0,0)
  else if (a.toNat ||| b.toNat) / 2^64 = 0 then
    let x := a.toNat % 2^64
    let y := b.toNat % 2^64
    (BitVec.ofNat 128 (x/y),BitVec.ofNat 128 (x%y))
  else
    let q := signedQuotient a b
    (q,a - b*q)

-- Both binary operators use the same div_zero fault predicate.
def signedFault (a b : BitVec 128) : Bool :=
  decide (b = 0 ∨ (a = BitVec.ofNat 128 (2^127) ∧ b = ~~~(0 : BitVec 128)))

def checkedSigned (a b : BitVec 128) : Option (Int × Int) :=
  if signedFault a b then none
  else some ((signed a b).1.toInt,(signed a b).2.toInt)

private theorem highBit (x : BitVec 128) : negative x = x.msb := by
  rw [negative,BitVec.msb_eq_decide]
  simp only [decide_eq_decide]
  change x.toNat / 2^127 ≠ 0 ↔ 2^127 ≤ x.toNat
  omega

theorem negative_correct (x : BitVec 128) : negative x = true ↔ x.toInt < 0 := by
  simp only [negative,decide_eq_true_eq,BitVec.toInt_neg_iff]
  omega

theorem magnitude_correct (x : BitVec 128) : (magnitude x).toNat = x.toInt.natAbs := by
  rw [magnitude,highBit]
  cases h : x.msb
  · simp only [Bool.false_eq_true,if_false,BitVec.toInt_eq_toNat_of_msb h,Int.natAbs_natCast]
  · simp only [if_true,BitVec.toInt_eq_neg_toNat_neg_of_msb_true h,Int.natAbs_neg,Int.natAbs_natCast]

private theorem wordDiv (x y : BitVec 128) :
    BitVec.ofNat 128 (x.toNat / y.toNat) = x.udiv y := by
  change BitVec.ofNat 128 (x.toNat / y.toNat) = x / y
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_udiv,Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self x.toNat y.toNat) x.isLt)]

private theorem wordRem (x y : BitVec 128) :
    BitVec.ofNat 128 (x.toNat % y.toNat) = x % y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_umod,Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.mod_le x.toNat y.toNat) x.isLt)]

theorem signedQuotient_correct {a b : BitVec 128} (nz : b ≠ 0) :
    signedQuotient a b = a.sdiv b := by
  have pos : 0 < (magnitude b).toNat := by
    have nr : b.toInt ≠ 0 := BitVec.toInt_ne.mpr nz
    rw [magnitude_correct]
    omega
  rw [signedQuotient,udiv_correct (magnitude a).isLt pos,wordDiv,BitVec.sdiv_eq]
  cases ha : a.msb <;> cases hb : b.msb <;> simp [magnitude,highBit,ha,hb]

private theorem mulSubtract (a b : BitVec 128) :
    a - b * (a.udiv b) = a % b := by
  rw [← wordDiv,← wordRem,BitVec.sub_eq_iff_eq_add]
  calc
    a = BitVec.ofNat 128 (a.toNat % b.toNat + b.toNat * (a.toNat / b.toNat)) := by
      rw [Nat.mod_add_div]
      simp
    _ = _ := by rw [BitVec.ofNat_add,BitVec.ofNat_mul]; simp

private theorem remainderIdentity (a b : BitVec 128) :
    a - b * (a.sdiv b) = a.srem b := by
  rw [BitVec.sdiv_eq,BitVec.srem_eq]
  cases ha : a.msb <;> cases hb : b.msb <;>
    simp [← mulSubtract,BitVec.sub_neg,BitVec.neg_sub]
  rw [BitVec.neg_add,BitVec.neg_neg]

theorem signed_correct (a b : BitVec 128) :
    signed a b = if b = 0 then (0,0) else (a.sdiv b,a.srem b) := by
  by_cases zero : b = 0
  · simp only [signed,if_pos zero]
  simp only [signed,if_neg zero]
  split
  next word =>
    have left : a.toNat ≤ (a.toNat ||| b.toNat) := Nat.left_le_or
    have right : b.toNat ≤ (a.toNat ||| b.toNat) := Nat.right_le_or
    have ha : a.toNat < 2^64 := by omega
    have hb : b.toNat < 2^64 := by omega
    have sa : a.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    have sb : b.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    simp only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,BitVec.sdiv_eq,BitVec.srem_eq,
      sa,sb,wordDiv,wordRem]
  next wide => rw [signedQuotient_correct zero,remainderIdentity]

theorem signedFault_correct (a b : BitVec 128) :
    signedFault a b = true ↔ b.toInt = 0 ∨ (a.toInt = -(2^127) ∧ b.toInt = -1) := by
  rw [signedFault,decide_eq_true_eq]
  rw [← BitVec.toInt_inj (x := b) (y := 0),
      ← BitVec.toInt_inj (x := a) (y := BitVec.ofNat 128 (2^127)),
      ← BitVec.toInt_inj (x := b) (y := ~~~(0 : BitVec 128))]
  rw [show (0 : BitVec 128).toInt = 0 by decide,
      show (BitVec.ofNat 128 (2^127)).toInt = -(2^127) by decide,
      show (~~~(0 : BitVec 128)).toInt = -1 by decide]

-- The helper remains total on the overflow input. The fault predicate
-- above prevents either raw output from being accepted as a checked value.
theorem signed_overflow :
    signed (BitVec.intMin 128) (-1) = (BitVec.intMin 128,0) := by
  rw [signed_correct]
  decide +kernel

theorem checkedSigned_correct (a b : BitVec 128) :
    checkedSigned a b = if b.toInt = 0 ∨ (a.toInt = -(2^127) ∧ b.toInt = -1) then none
      else some (a.toInt.tdiv b.toInt,a.toInt.tmod b.toInt) := by
  unfold checkedSigned
  by_cases bad : signedFault a b = true
  · rw [if_pos bad,if_pos ((signedFault_correct a b).mp bad)]
  have good := mt (signedFault_correct a b).mpr bad
  have nz : b ≠ 0 := by
    intro zero
    exact good (.inl (by rw [zero]; decide))
  have safe : a ≠ BitVec.intMin 128 ∨ b ≠ -1 := by
    by_cases low : a = BitVec.intMin 128
    · right
      intro minusOne
      exact good (.inr (by rw [low,minusOne]; decide))
    · exact .inl low
  rw [if_neg bad,if_neg good,signed_correct,if_neg nz]
  simp only [BitVec.toInt_sdiv_of_ne_or_ne a b safe,BitVec.toInt_srem]

#print axioms normalization
#print axioms estimate
#print axioms digit
#print axioms large
#print axioms appendDigit
#print axioms remainder
#print axioms shiftWindow
#print axioms packed
#print axioms smallPath_correct
#print axioms prepare_correct
#print axioms mediumPath_correct
#print axioms udiv_correct
#print axioms unsigned_correct
#print axioms computedRemainder
#print axioms negative_correct
#print axioms magnitude_correct
#print axioms signedQuotient_correct
#print axioms signed_correct
#print axioms signedFault_correct
#print axioms signed_overflow
#print axioms checkedSigned_correct
end Makoto.WideDivision
