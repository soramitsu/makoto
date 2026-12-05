import Std

/-! Value-preservation lemmas for the little-endian loops in kernel.mkt. -/
namespace NativeProof.Limbs

def base : Nat := 4294967296

theorem mask_word (w : UInt64) : (w &&& 0xffffffff).toNat = w.toNat % base := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

theorem shift_word (w : UInt64) : (w >>> 32).toNat = w.toNat / base := by
  rw [UInt64.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow _ 32

theorem digit_product (a b : UInt64) (ha : a.toNat < base) (hb : b.toNat < base) :
    (a*b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]
  change a.toNat * b.toNat < base * base
  exact Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide : 0 < base)

def eval : List Nat → Nat
  | [] => 0
  | digit :: tail => digit + base * eval tail

/-- Run the digit loop starting at the current offset. Its second result is
the carry left at the end of the accumulator. A nonzero carry rejects. -/
def carry (digits : List Nat) (v : Nat) : List Nat × Nat :=
  match digits with
  | [] => ([], v)
  | d :: ds =>
    let next := d + v % base
    let rest := carry ds (v / base + next / base)
    (next % base :: rest.1, rest.2)

theorem carry_value (ds : List Nat) (v : Nat) :
    eval (carry ds v).1 + base^ds.length * (carry ds v).2 = eval ds + v := by
  induction ds generalizing v with
  | nil => simp [carry, eval]
  | cons d ds ih =>
    let next := d + v % base
    let c := v / base + next / base
    have hv := Nat.mod_add_div v base
    have hn := Nat.mod_add_div next base
    have hi := congrArg (base * ·) (ih c)
    simp only [Nat.mul_add] at hi
    change next % base + base * eval (carry ds c).1 +
      base^(ds.length+1) * (carry ds c).2 = d + base * eval ds + v
    rw [Nat.pow_succ, Nat.mul_comm (base^ds.length) base, Nat.mul_assoc,
        Nat.add_assoc, hi, Nat.mul_add]
    dsimp only [c, next] at *
    simp only [Nat.mul_add] at *
    unfold base at *
    omega

theorem add_at_value (before ds : List Nat) (v : Nat) (ok : (carry ds v).2 = 0) :
    eval (before ++ (carry ds v).1) = eval (before ++ ds) + base^before.length * v := by
  induction before with
  | nil => simpa [ok] using carry_value ds v
  | cons a tail ih =>
    simp only [List.cons_append, eval, ih, Nat.mul_add, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (base ^ tail.length) base, Nat.mul_assoc, Nat.add_assoc]

/-- All additions in the carry loop fit the checked Makoto u64 arithmetic
provided the starting limbs are normalized and the incoming value fits u64. -/
theorem carry_limits (d v : Nat) (hd : d < base) (hv : v < 2^64) :
    d + v % base < 2^64 ∧ v / base + (d + v % base) / base < 2^64 ∧
    (d + v % base) % base < base := by
  have hlo := Nat.mod_lt v (by decide : base > 0)
  have hc := Nat.mod_lt (d + v % base) (by decide : base > 0)
  unfold base at *
  omega

private theorem sum_product_bound (xs : List (Nat × Nat)) (a b : Nat)
    (h : ∀ p ∈ xs, p.1 ≤ a ∧ p.2 ≤ b) :
    (xs.map fun p => p.1 * p.2).sum ≤ xs.length * (a * b) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h x (by simp)
    have hx := Nat.mul_le_mul a b
    have ht := ih (by intro p hp; exact h p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The fast accumulator on each sign has at most 2^16 summands and the
same small-product guards as the Makoto source. -/
theorem short_bound (xs : List (Nat × Nat)) (n : xs.length ≤ 65536)
    (h : ∀ p ∈ xs, p.1 ≤ 0xffffffff ∧ p.2 ≤ 0xffff) :
    (xs.map fun p => p.1 * p.2).sum < 2^64 := by
  have := sum_product_bound xs _ _ h
  omega

/-- Seven 32-bit digits can store the entire sign bucket, even if every
row carries a maximum unsigned 128-by-64-bit product of the same sign. -/
theorem wide_bound (xs : List (Nat × Nat)) (n : xs.length ≤ 65536)
    (h : ∀ p ∈ xs, p.1 ≤ 2^128-1 ∧ p.2 ≤ 2^64-1) :
    (xs.map fun p => p.1 * p.2).sum < base^7 := by
  have := sum_product_bound xs _ _ h
  unfold base
  omega

/-- The four digits of the 128-bit coefficient and two digits of the
64-bit multiplier have exactly the place values used by add_product. -/
theorem product_value (lo hi weight : Nat) :
    (lo % base + base * (lo / base) + base^2 * (hi % base) + base^3 * (hi / base)) *
        (weight % base + base * (weight / base)) = (lo + 2^64 * hi) * weight := by
  rw [Nat.mod_add_div, Nat.mod_add_div]
  have h := congrArg (base^2 * ·) (Nat.mod_add_div hi base)
  simp only [Nat.mul_add] at h
  rw [show base^3 = base^2 * base by decide, Nat.mul_assoc (base^2) base, Nat.add_assoc, h]
  rfl

/-- The comparison loop reads the last limb first. -/
def highValue : List Nat → Nat
  | [] => 0
  | d :: tail => d * base^tail.length + highValue tail

def greater : List Nat → List Nat → Bool
  | l :: ls, r :: rs => if l = r then greater ls rs else decide (l > r)
  | _, _ => false

def Normal (ds : List Nat) := ∀ d ∈ ds, d < base

private theorem high_bound (ds : List Nat) (h : Normal ds) : highValue ds < base^ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have htail := ih (by intro a ha; exact h a (List.mem_cons_of_mem _ ha))
    have hd := h d (by simp)
    have bound := Nat.mul_le_mul_right (base^ds.length) (show d+1 ≤ base by omega)
    change d * base^ds.length + highValue ds < base^(ds.length+1)
    rw [Nat.pow_succ, Nat.mul_comm (base^ds.length) base]
    simp only [Nat.add_mul, Nat.one_mul] at bound
    omega

theorem greater_true (ls rs : List Nat) (lengths : ls.length = rs.length)
    (normal : Normal rs) (accept : greater ls rs = true) : highValue rs < highValue ls := by
  induction ls generalizing rs with
  | nil => cases rs <;> simp [greater] at accept
  | cons l ls ih =>
    cases rs with
    | nil => simp [greater] at accept
    | cons r rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
      have hr : Normal rs := by intro a ha; exact normal a (List.mem_cons_of_mem _ ha)
      by_cases same : l = r
      · subst r
        simp only [greater] at accept
        simp only [highValue, lengths]
        exact Nat.add_lt_add_left (ih _ lengths hr accept) _
      · simp [greater, same] at accept
        have hb := high_bound rs hr
        have hm := Nat.mul_le_mul_right (base^rs.length) (show r+1 ≤ l by omega)
        simp only [Nat.add_mul, Nat.one_mul] at hm
        simp only [highValue, lengths]
        omega

private theorem reverse_or_same (a b : List Nat) (lengths : a.length = b.length)
    (no : greater a b = false) : greater b a = true ∨ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at lengths
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
      by_cases same : x = y
      · subst y
        simp only [greater] at no ⊢
        exact (ih ys lengths no).imp id (congrArg (x :: ·))
      · left
        simp [greater, same] at no
        simp [greater, Ne.symm same]; omega

theorem greater_exact (a b : List Nat) (lengths : a.length = b.length)
    (na : Normal a) (nb : Normal b) : greater a b = decide (highValue b < highValue a) := by
  cases h : greater a b with
  | true => simp [greater_true _ _ lengths nb h]
  | false =>
    rcases reverse_or_same _ _ lengths h with reverse | same
    · have lt := greater_true _ _ lengths.symm na reverse
      simp [Nat.not_lt_of_ge (Nat.le_of_lt lt)]
    · subst b; simp

private theorem high_append (ds : List Nat) (d : Nat) :
    highValue (ds ++ [d]) = base * highValue ds + d := by
  induction ds with
  | nil => simp [highValue]
  | cons a ds ih =>
    simp only [List.cons_append, highValue, ih, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (base^ds.length) base, ← Nat.mul_assoc,
      Nat.mul_comm a base, Nat.mul_assoc, Nat.add_assoc]

theorem high_reverse (ds : List Nat) : highValue ds.reverse = eval ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [List.reverse_cons, high_append, ih, eval, Nat.add_comm]

theorem eval_bound (ds : List Nat) (h : Normal ds) : eval ds < base^ds.length := by
  have rev : Normal ds.reverse := by simpa [Normal] using h
  simpa only [high_reverse, List.length_reverse] using high_bound ds.reverse rev

end NativeProof.Limbs
