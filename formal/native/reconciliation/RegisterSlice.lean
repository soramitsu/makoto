import Std

/-! Bitfields in the sequential Arm emulator. Integers denote nonnegative
GMP values. Lengths and scalar conversions denote unsigned LP64 operations.
Scratch and output cells must be live, writable and disjoint from live inputs. -/
namespace NiuePay.RegisterSlice
set_option autoImplicit false

structure Span where
  hi : Nat
  lo : Nat
  deriving DecidableEq

def Span.size (r : Span) := r.hi - r.lo + 1

def Span.ok (r : Span) (w : Nat) : Prop :=
  r.lo ≤ r.hi ∧ r.hi < w ∧ w ≤ 128 ∧ r.size ≤ 64

instance (r : Span) (w : Nat) : Decidable (r.ok w) := by unfold Span.ok; infer_instance

def subLen (r : Span) : Nat :=
  (BitVec.ofNat 64 r.hi - (BitVec.ofNat 64 r.lo - 1)).toNat

def mask (n : Nat) := if 64 - n ≥ 64 then 0 else (2^64 - 1 : Nat) >>> (64 - n)

def slice (r : Span) (x : Nat) := x / 2^r.lo % 2^r.size

def get (w : Nat) (r : Span) (x : Nat) :=
  if w ≤ 64 then mask r.size &&& (x >>> r.lo)
  else ((x / 2^r.lo) &&& (2^subLen r - 1)) % 2^64

variable {r : Span} {w : Nat}

theorem length_eq (ok : r.ok w) : subLen r = r.size := by
  rcases ok with ⟨a,b,c,d⟩
  -- Both subtractions are unsigned, including 0 - 1.
  simp only [subLen, Span.size, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
  omega

theorem mask_eq (n : Nat) (small : n ≤ 64) : mask n = 2^n - 1 := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold mask
    rw [if_neg (by omega)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem bound_change {x n m : Nat} (a : x < 2^n) (b : n ≤ m) : x < 2^m :=
  Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide : 0 < 2) b)

theorem get_eq (ok : r.ok w) (x : Nat) : get w r x = slice r x := by
  unfold get slice
  rw [mask_eq _ ok.2.2.2, length_eq ok, Nat.and_comm, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (bound_change (Nat.mod_lt _ (Nat.two_pow_pos r.size)) ok.2.2.2)]
  split <;> rfl

-- Set or clear one bit in a nonnegative integer. Attribute the bit
-- operations here to the stated mpz_setbit and mpz_clrbit contracts.
def writeBit (x j : Nat) (v : Bool) :=
  if v then x ||| 2^j else x ^^^ (x &&& 2^j)

theorem write_one (x j : Nat) (v : Bool) (i : Nat) :
    (writeBit x j v).testBit i = if j = i then v else x.testBit i := by
  cases v <;> by_cases h : j = i <;>
    simp [writeBit, h]

def loop (m x y : Nat) : Nat → Nat
  | 0 => x
  | k+1 => writeBit (loop m x y k) (k + m) (y.testBit k)

theorem iteration (m x y k i : Nat) :
    (loop m x y k).testBit i =
    if m ≤ i ∧ i < m + k then y.testBit (i - m) else x.testBit i := by
  induction k with
  | zero => rw [loop,if_neg (by omega)]
  | succ k ih =>
    rw [loop,write_one,ih]
    by_cases h : k + m = i
    · rw [if_pos h, if_pos (show m ≤ i ∧ i < m + (k+1) from by omega)]
      rw [show i - m = k from by omega]
    · simp only [if_neg h, show (m ≤ i ∧ i < m + (k+1)) = (m ≤ i ∧ i < m + k) by
          apply propext; omega]

def update (w : Nat) (r : Span) (x y : Nat) :=
  let old := if w ≤ 64 then x &&& mask w else x
  let arg := y &&& mask r.size
  let out := loop r.lo old arg (subLen r)
  if w ≤ 64 then out % 2^64 else out

def inserted (r : Span) (x y i : Nat) :=
  if r.lo ≤ i ∧ i ≤ r.hi then y.testBit (i - r.lo) else x.testBit i

theorem high_zero {x w i : Nat} (small : x < 2^w) (above : w ≤ i) :
    x.testBit i = false := Nat.testBit_lt_two_pow (bound_change small above)

theorem via_bits {x w : Nat} (h : ∀ i, w ≤ i → x.testBit i = false) : x < 2^w := by
  have e : x % 2^w = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases lt : i < w
    · simp [lt]
    · simp [lt,h i (by omega)]
  exact e ▸ Nat.mod_lt x (Nat.two_pow_pos w)

theorem update_eq (ok : r.ok w) {x : Nat} (small : x < 2^w) (y : Nat) :
    update w r x y < 2^w ∧ ∀ i, (update w r x y).testBit i = inserted r x y i := by
  have init : (if w ≤ 64 then x &&& mask w else x) = x := by
    split
    · rename_i h
      rw [mask_eq _ h,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt small]
    · rfl
  unfold update
  rw [init,length_eq ok,mask_eq _ ok.2.2.2,Nat.and_two_pow_sub_one_eq_mod]
  have a := ok.1
  have b := ok.2.1
  let z := loop r.lo x (y % 2^r.size) r.size
  have result (i : Nat) : z.testBit i = inserted r x y i := by
    have span : (r.lo ≤ i ∧ i < r.lo + r.size) = (r.lo ≤ i ∧ i ≤ r.hi) := by
      unfold Span.size; apply propext; omega
    unfold z inserted
    simp only [iteration,span]
    split
    · rw [Nat.testBit_mod_two_pow,decide_eq_true (show i - r.lo < r.size by
            unfold Span.size; omega),Bool.true_and]
    · rfl
  have bounded : z < 2^w := by
    apply via_bits
    intro i hi
    rw [result,inserted,if_neg (by omega)]
    exact high_zero small hi
  change (if w ≤ 64 then z % 2^64 else z) < 2^w ∧
    ∀ i, (if w ≤ 64 then z % 2^64 else z).testBit i = inserted r x y i
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt (bound_change bounded h)]
    exact ⟨bounded,result⟩
  · exact ⟨bounded,result⟩

theorem read_after_write (ok : r.ok w) {x y : Nat} (small : x < 2^w) (arg : y < 2^r.size) :
    get w r (update w r x y) = y := by
  rw [get_eq ok, slice]
  apply Nat.eq_of_testBit_eq
  intro i
  have := ok.1
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, (update_eq ok small y).2,
      inserted,Nat.add_sub_cancel]
  by_cases lt : i < r.size
  · rw [if_pos (by unfold Span.size at lt; omega),decide_eq_true lt,Bool.true_and]
  · simp [lt,high_zero arg (show r.size ≤ i by omega)]

#print axioms length_eq
#print axioms mask_eq
#print axioms get_eq
#print axioms iteration
#print axioms update_eq
#print axioms read_after_write
end NiuePay.RegisterSlice
