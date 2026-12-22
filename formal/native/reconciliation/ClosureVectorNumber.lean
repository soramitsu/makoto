import IntegratedFloatRounding

/-! Exact arithmetic at the generated FPToFixed and SatQ interfaces. -/
namespace NiuePay.ClosureVectorNumber
open NiuePay.IntegratedFloatRounding
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A positive power of two has denominator one until the final inversion.
    This loop uses the odd decrement and even square steps in real_power. -/
def powering (a b n : Nat) : Nat :=
  if h : n = 0 then a
  else if n % 2 = 1 then powering (a*b) b (n-1)
  else powering a (b*b) (n/2)
termination_by n

theorem exponentiation (a b n : Nat) : powering a b n = a*b^n := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    rw [powering]
    split
    · next h => simp [h]
    · split
      · rw [ih _ (by omega), Nat.mul_assoc, ← Nat.pow_succ', show (n-1).succ=n by omega]
      · rw [ih _ (by omega), ← Nat.pow_two, ← Nat.pow_mul, show 2*(n/2)=n by omega]

def power (n : Nat) : Nat := powering 1 2 n

theorem powers (n : Nat) : power n = 2^n := by simp [power,exponentiation]

/-- Values at the real/integer boundary. An arbitrary positive denominator
    permits unreduced fractions. -/
structure Magnitude where
  num : Nat
  den : Nat
  positive : den > 0

def signed (negative : Bool) (n : Int) := if negative then -n else n

def branch (m : Direction) (q r d : Int) : Int :=
  let raise := match m with
    | .nearestEven => if 2*r > d then true else if 2*r = d then (q%2 == 1) else false
    | .positive => r != 0
    | .negative => false
    | .zero => if r != 0 then decide (q < 0) else false
    | .nearestAway => if 2*r > d then true else if 2*r = d then decide (q ≥ 0) else false
  if raise then q+1 else q

theorem branching (m : Direction) (q r d : Int) :
    branch m q r d = fromFloor m q r d := by
  cases m <;> simp [branch,fromFloor] <;> grind

/-- The residual numerator comes from sub_real(x,to_real(round_down(x))). -/
def generated (m : Direction) (n d : Int) : Int × Bool :=
  let q := n / d
  let error := n - q * d
  (branch m q error d, error != 0)

def source (m : Direction) (n d : Int) : Int × Bool :=
  (fromFloor m (n/d) (n%d) d, n%d != 0)

theorem floor (m : Direction) (n d : Int) : generated m n d = source m n d := by
  have h := Int.ediv_mul_add_emod n d
  simp only [generated,source,branching,show n - n / d * d = n % d by omega]

theorem splitNegative (n d : Int) (pos : d > 0) :
    (if n%d = 0 then (-n)/d = -(n/d) ∧ (-n)%d = 0
     else (-n)/d = -(n/d)-1 ∧ (-n)%d = d-n%d) := by
  have decomposition := Int.ediv_mul_add_emod n d
  have inverse := Int.ediv_mul_add_emod (-n) d
  have lo := Int.emod_nonneg n (by omega : d ≠ 0)
  have hi := Int.emod_lt_of_pos n pos
  split
  · have eq : (-n)/d = -(n/d) := by
      rw [Int.ediv_eq_iff_of_pos pos,Int.neg_mul]
      omega
    rw [eq,Int.neg_mul] at inverse
    exact ⟨eq,by omega⟩
  · have eq : (-n)/d = -(n/d)-1 := by
      rw [Int.ediv_eq_iff_of_pos pos,Int.sub_mul,Int.neg_mul,Int.one_mul]
      omega
    rw [eq,Int.sub_mul,Int.neg_mul,Int.one_mul] at inverse
    exact ⟨eq,by omega⟩

theorem magnitude (m : Direction) (neg : Bool) (x : Magnitude) :
    let n : Int := x.num
    let d : Int := x.den
    generated m (signed neg n) d =
      (fromMagnitude m neg (n/d) (n%d) d, n%d != 0) := by
  dsimp only
  have hd : 0 < (x.den : Int) := by have := x.positive; omega
  have hq := Int.ediv_nonneg (Int.natCast_nonneg x.num) (Int.le_of_lt hd)
  have hr := Int.emod_nonneg (x.num : Int) (by omega : (x.den : Int) ≠ 0)
  have lt := Int.emod_lt_of_pos (x.num : Int) hd
  rw [floor,agreement m neg _ _ _ hq hr lt]
  cases neg with
  | false => rfl
  | true =>
    have h := splitNegative (x.num : Int) x.den hd
    by_cases e : (x.num : Int) % x.den = 0
    · rw [if_pos e] at h
      simp [source,signed,h.1,h.2,e]
    · rw [if_neg e] at h
      have ne : (x.den : Int) - (x.num : Int) % x.den ≠ 0 := by omega
      simp [source,signed,h.1,h.2,e]
      grind


theorem scaledQuotient (n d k : Int) (pos : d > 0) (mult : k > 0) :
    n*k / (d*k) = n/d := by
  obtain ⟨left,right⟩ := (Int.ediv_eq_iff_of_pos pos).mp (rfl : n/d = n/d)
  rw [Int.ediv_eq_iff_of_pos (Int.mul_pos pos mult),← Int.mul_assoc,
      ← Int.add_mul,Int.mul_le_mul_iff_of_pos_right mult,Int.mul_lt_mul_right mult]
  exact ⟨left,right⟩

theorem scaledRound (m : Direction) (q r d k : Int) (hk : k > 0) :
    fromFloor m q (r*k) (d*k) = fromFloor m q r d := by
  have ne : k ≠ 0 := by omega
  cases m <;> simp [fromFloor,← Int.mul_assoc,Int.mul_eq_mul_right_iff ne,
                    Int.mul_eq_zero,ne,GT.gt,Int.mul_lt_mul_right hk]

theorem scaled (m : Direction) (n d k : Int) (pos : d > 0) (mult : k > 0) :
    generated m (n*k) (d*k) = generated m n d := by
  have ne : k ≠ 0 := by omega
  simp only [generated,branching,scaledQuotient n d k pos mult,← Int.mul_assoc,← Int.sub_mul,
      scaledRound _ _ _ _ k mult]
  have eq : ((n - n/d*d)*k != 0) = (n - n/d*d != 0) := by
    by_cases zero : n - n/d*d = 0
    · simp [zero]
    · have prod : (n - n/d*d)*k ≠ 0 := by simp [Int.mul_eq_zero,zero,ne]
      grind
  rw [eq]

/-- Reduction of a rational by the GMP runtime preserves the rounded
    result and the inexact test. Neither presentation must be reduced. -/
theorem rational (m : Direction) (n d n' d' : Int) (pos : d > 0) (pos' : d' > 0)
    (same : n*d' = n'*d) :
    generated m n d = generated m n' d' := by
  rw [← scaled m n d d' pos pos',← scaled m n' d' d pos' pos,same,Int.mul_comm d d']

def lo (w : Nat) (unsigned : Bool) : Int := if unsigned then 0 else -(2^(w-1))
def hi (w : Nat) (unsigned : Bool) : Int := (2 ^ (if unsigned then w else w-1)) - 1

def low (w : Nat) (z : Int) : BitVec w :=
  BitVec.ofNat w (z % (↑(2^w : Nat) : Int)).toNat

theorem lowBits (w : Nat) (z : Int) : low w z = BitVec.ofInt w z := by
  rw [← BitVec.toNat_inj,low,BitVec.toNat_ofNat,BitVec.toNat_ofInt]
  have positive : 0 < (↑(2^w : Nat) : Int) := by
    have p : (0:Nat) < 2^w := Nat.pow_pos (by decide)
    omega
  apply Nat.mod_eq_of_lt
  rw [Int.toNat_lt (Int.emod_nonneg _ (by omega))]
  exact Int.emod_lt_of_pos _ positive

def emittedSat (w : Nat) (unsigned : Bool) (z : Int) : BitVec w × Bool :=
  let a := lo w unsigned
  let b := hi w unsigned
  if z > b then (low w b,true)
  else if z < a then (low w a,true)
  else (low w z,false)

def specSat (w : Nat) (unsigned : Bool) (z : Int) : BitVec w × Bool :=
  let a := lo w unsigned
  let b := hi w unsigned
  (BitVec.ofInt w (max a (min z b)),decide (z < a ∨ z > b))

theorem sat (w : Nat) (unsigned : Bool) (z : Int) :
    emittedSat w unsigned z = specSat w unsigned z := by
  have range : lo w unsigned ≤ hi w unsigned := by
    have hu : (0:Int) < 2^w := Int.pow_pos (by decide)
    have hs : (0:Int) < 2^(w-1) := Int.pow_pos (by decide)
    cases unsigned <;> simp [lo,hi] <;> omega
  simp only [emittedSat,specSat,lowBits]
  split
  · rw [Int.min_eq_right (by omega), Int.max_eq_right range,decide_eq_true (by omega)]
  · split
    · rw [Int.min_eq_left (by omega),Int.max_eq_left (by omega),decide_eq_true (by omega)]
    · rw [Int.min_eq_left (by omega),Int.max_eq_right (by omega),decide_eq_false (by omega)]

#print axioms exponentiation
#print axioms powers
#print axioms branching
#print axioms floor
#print axioms splitNegative
#print axioms magnitude
#print axioms scaledQuotient
#print axioms scaledRound
#print axioms scaled
#print axioms rational
#print axioms lowBits
#print axioms sat
end NiuePay.ClosureVectorNumber
