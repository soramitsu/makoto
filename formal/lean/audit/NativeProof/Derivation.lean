import audit.NativeProof.Kernel

namespace NativeProof.Derivation

/-- Semantic interpretations of the inference nodes, indexed by their exact
assumption and conclusion. An arithmetic leaf carries accepted limb evidence
for all regenerated branches. A finite constructor split needs a covering set. -/
inductive Tree : Prop → Prop → Type 1 where
  | arithmetic (premise claim : Formula) (xs : List Int)
      (evidence : ∀ b ∈ (Formula.both premise (.neg claim)).branches true,
        ∃ w, Limbs.limbCertifies b w xs.length = true) :
      Tree (premise.truth xs = true) (claim.truth xs = true)
  | both {h p q : Prop} : Tree h p → Tree h q → Tree h (p ∧ q)
  | left {h p q : Prop} : Tree h p → Tree h (p ∨ q)
  | right {h p q : Prop} : Tree h q → Tree h (p ∨ q)
  | implication {h p q : Prop} : Tree (h ∧ p) q → Tree h (p → q)
  | iff {h p q : Prop} : Tree (h ∧ p) q → Tree (h ∧ q) p → Tree h (p ↔ q)
  | universal {α : Type} {h : Prop} {p : α → Prop} :
      (∀ x, Tree h (p x)) → Tree h (∀ x, p x)
  | witness {α : Type} {h : Prop} {p : α → Prop} (v : α) :
      Tree h (p v) → Tree h (∃ x, p x)
  | existsPremise {α : Type} {h c : Prop} {p : α → Prop} :
      (∀ x, Tree (h ∧ p x) c) → Tree (h ∧ ∃ x, p x) c
  | orPremise {h p q c : Prop} : Tree (h ∧ p) c → Tree (h ∧ q) c → Tree (h ∧ (p ∨ q)) c
  | branch {h c : Prop} (p : Prop) : Tree (h ∧ p) c → Tree (h ∧ ¬p) c → Tree h c
  | option {α : Type} {h c : Prop} (v : Option α) : Tree (h ∧ v = none) c →
      (∀ x, Tree (h ∧ v = some x) c) → Tree h c
  | finite {α : Type} {h c : Prop} (v : α) (constructors : List α)
      (covered : ∀ x, x ∈ constructors) : (∀ x ∈ constructors, Tree (h ∧ v = x) c) → Tree h c
  | weaken {h k c : Prop} : (h → k) → Tree k c → Tree h c
  | rewrite {h p q : Prop} : (h → (q ↔ p)) → Tree h q → Tree h p

theorem tree_sound {h p : Prop} (t : Tree h p) (assumed : h) : p := by
  induction t with
  | arithmetic a b xs ev => exact Limbs.limb_implication_sound _ _ _ ev xs rfl assumed
  | both _ _ lp rp => exact ⟨lp assumed, rp assumed⟩
  | left _ ih => exact Or.inl (ih assumed)
  | right _ ih => exact Or.inr (ih assumed)
  | implication _ ih => exact fun v => ih ⟨assumed, v⟩
  | iff _ _ lp rp => exact ⟨fun v => lp ⟨assumed, v⟩, fun v => rp ⟨assumed, v⟩⟩
  | universal _ ih => exact fun x => ih x assumed
  | witness v _ ih => exact ⟨v, ih assumed⟩
  | existsPremise _ ih =>
    obtain ⟨h, x, hx⟩ := assumed
    exact ih x ⟨h, hx⟩
  | orPremise _ _ lp rp => exact assumed.2.elim (fun p => lp ⟨assumed.1, p⟩) (fun q => rp ⟨assumed.1, q⟩)
  | branch p _ _ lp rp =>
    by_cases hp : p
    · exact lp ⟨assumed, hp⟩
    · exact rp ⟨assumed, hp⟩
  | option v _ _ no yes =>
    cases hv : v with
    | none => exact no ⟨assumed, hv⟩
    | some x => exact yes x ⟨assumed, hv⟩
  | finite v cs cover _ ih => exact ih v (cover v) ⟨assumed, rfl⟩
  | weaken hk _ ih => exact ih (hk assumed)
  | rewrite same _ ih => exact (same assumed).mp (ih assumed)

/-- A floor cut on a nonnegative weighted combination preserves every integer
valuation. The variable coefficients must be exact multiples of the divisor. -/
theorem weighted_integer_cut (rows : WeightedRows) (xs : List Int) (cut : Row) (g : Int)
    (hg : 0 < g) (hc : cut 0 = (weighted rows 0) / g)
    (scale : ∀ j, 0 < j → weighted rows j = g * cut j)
    (sat : ∀ p ∈ rows, 0 ≤ value p.2 xs) : 0 ≤ value cut xs := by
  have congr (j : Nat) (positive : 0 < j) (vs : List Int) :
      dot (weighted rows) j vs = dot (fun i => g * cut i) j vs := by
    induction vs generalizing j with
    | nil => rfl
    | cons x rest ih => simp only [dot, scale j positive, ih (j+1) (by omega)]
  have sum := weighted_nonneg rows xs sat
  simp only [value, congr 1 (by decide) xs, dot_mul] at sum
  simpa only [value, hc] using (reduce_row _ g _ hg).mp sum

/-- If two accepted words start at the same cell, their mathematical values
agree. The converse of the decoding recurrence is unnecessary. -/
theorem radix_unique (r : Int) (hr : 2 ≤ r) (cell : Int → Int) (enc : Int → Int → Prop)
    (unfolding : ∀ i v, enc i v → 0 ≤ v ∧
      (if v < r then cell i = v else cell i = r + v % r ∧ enc (i+1) (v/r)))
    (i x y : Int) (hx : enc i x) (hy : enc i y) : x = y := by
  have descend (n : Nat) (i x y : Int) (hn : x.toNat = n) (hx : enc i x) (hy : enc i y) : x = y := by
    induction n using Nat.strongRecOn generalizing i x y with
    | ind n ih =>
      obtain ⟨xpos, dx⟩ := unfolding i x hx
      obtain ⟨ypos, dy⟩ := unfolding i y hy
      by_cases bx : x < r <;> by_cases by' : y < r <;> simp [bx, by'] at dx dy
      · omega
      · have := Int.emod_nonneg y (by omega : r ≠ 0)
        omega
      · have := Int.emod_nonneg x (by omega : r ≠ 0)
        omega
      · have lt' := Int.ediv_lt_self_of_pos_of_ne_one (by omega : 0 < x) (by omega : r ≠ 1)
        have nonneg := Int.ediv_nonneg xpos (by omega : 0 ≤ r)
        have ltNat : (x/r).toNat < n := by omega
        have quot := ih _ ltNat (i+1) (x/r) (y/r) rfl dx.2 dy.2
        have digit : x % r = y % r := by omega
        calc x = x % r + r * (x / r) := (Int.emod_add_mul_ediv x r).symm
             _ = y % r + r * (y / r) := by rw [digit, quot]
             _ = y := Int.emod_add_mul_ediv y r
  exact descend _ i x y rfl hx hy

/-- Both the terminal position and decoded value are determined by a
prefix's input and mode, including a fixed-width decoder with an arbitrary
pure integer read. -/
theorem prefix_unique (mode : Bool) (at_ fixedWidth : Int) (groups : Int → Int)
    (codec : Int → Prop) (fixedValue : Int) (uniq : ∀ x y, codec x → codec y → x = y)
    (accepted : Int → Int → Prop)
    (shape : ∀ e v, accepted e v →
      (mode = true → e = at_ + groups v ∧ codec v) ∧
      (mode ≠ true → e = at_ + fixedWidth ∧ fixedValue = v))
    (e f x y : Int) (hx : accepted e x) (hy : accepted f y) : e = f ∧ x = y := by
  by_cases h : mode = true
  · have a := (shape e x hx).1 h
    have b := (shape f y hy).1 h
    have u := uniq x y a.2 b.2
    exact ⟨by rw [a.1, b.1, u], u⟩
  · have a := (shape e x hx).2 h
    have b := (shape f y hy).2 h
    exact ⟨a.1.trans b.1.symm, a.2.symm.trans b.2⟩

/-- These are the two rows for a positive constant divisor, the remainder
bounds, and the equality used when both results occur in one class matrix. -/
theorem division_rows (x d : Int) (hd : 0 < d) :
    0 ≤ x - d*(x/d) ∧ 0 ≤ d-1-x+d*(x/d) ∧
    0 ≤ x%d ∧ 0 ≤ d-1-x%d ∧ x = x%d + d*(x/d) := by
  have low := Int.emod_nonneg x (by omega : d ≠ 0)
  have high := Int.emod_lt_of_pos x hd
  have exactSum := Int.emod_add_mul_ediv x d
  omega

theorem disequality_rows (x y : Int) : x ≠ y ↔ 0 ≤ y-x-1 ∨ 0 ≤ x-y-1 := by omega

/-- The finite interval rule includes the two unbounded tails. -/
theorem bounded_cases (p : Int → Prop) (stop : Nat)
    (lo : ∀ n < 0, p n) (hi : ∀ n, (stop : Int) ≤ n → p n)
    (cells : ∀ k : Fin stop, p k.val) (x : Int) : p x := by
  by_cases lower : x < 0
  · exact lo x lower
  by_cases upper : (stop : Int) ≤ x
  · exact hi x upper
  have h : x.toNat < stop := by omega
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ x)] using cells ⟨x.toNat,h⟩

theorem invert_default {α : Type} (p : Prop) [Decidable p] (a b : α) (valid : α → Prop)
    (observed : valid (if p then a else b)) (rejected : ¬ valid b) :
    p ∧ (if p then a else b) = a ∧ valid a := by
  by_cases hp : p
  · exact ⟨hp, if_pos hp, by simpa only [if_pos hp] using observed⟩
  · exact False.elim (rejected (by simpa only [if_neg hp] using observed))

/-- Subtracting a multiple of a satisfied equality preserves a row's value. -/
theorem eliminate_pivot (a b k : Int) (hb : b = 0) : a - k*b = a := by simp [hb]

theorem opposite_rows (x : Int) (h : 0 ≤ x) (opp : 0 ≤ -x) : x = 0 := by omega

/-- A continuation byte has a nonzero remaining quotient. A recursive
high digit reaching zero can therefore never be the terminal byte. -/
theorem marked_digit (r v : Int) (hr : 2 ≤ r) (hv : r ≤ v) :
    r ≤ r + v % r ∧ r + v % r < r+r ∧ 0 < v/r := by
  have lo := Int.emod_nonneg v (by omega : r ≠ 0)
  have hi := Int.emod_lt_of_pos v (by omega : 0 < r)
  have positive : (1 : Int) ≤ v/r := Int.le_ediv_of_mul_le (by omega) (by simpa using hv)
  exact ⟨by omega, by omega, by omega⟩

theorem excluding_option_arm {α : Type} (o : Option α) (accept : α → Prop) (missing : Prop)
    (observed : match o with | some x => accept x | none => missing) (absent : ¬ missing) :
    ∃ x, o = some x ∧ accept x := by
  cases o with
  | none => exact False.elim (absent observed)
  | some v => exact ⟨v, rfl, observed⟩

theorem interval_remainder (n d k : Int) (lo : k*d ≤ n) (hi : n < k*d + d) :
    n % d = n - k*d := by
  have h : (n - k*d) % d = n - k*d := Int.emod_eq_of_lt (by omega) (by omega)
  have expand : n = (n - k*d) + k*d := by omega
  calc n % d = ((n-k*d) + k*d) % d := congrArg (· % d) expand
       _ = (n-k*d) % d := Int.add_mul_emod_self_right ..
       _ = n-k*d := h

theorem shifted_quotient (n m k shift : Int) (hk : 0 < k) (h : n-m = shift*k) :
    n/k = m/k + shift := by
  have he : n = m + shift*k := by omega
  rw [he, Int.add_mul_ediv_right _ _ (by omega : k ≠ 0)]

theorem transfer_multiple (n m k shift : Int) (hk : 0 < k) (hm : m % k = 0)
    (h : n-m = shift*k ∨ n+m = shift*k) : n/k*k = n := by
  have exactM := Int.ediv_mul_cancel_of_emod_eq_zero hm
  have witness : ∃ q, n = q*k := by
    rcases h with diff | sum
    · refine ⟨shift + m/k, ?_⟩
      rw [Int.add_mul, exactM]
      omega
    · refine ⟨shift - m/k, ?_⟩
      rw [Int.sub_mul, exactM]
      omega
  obtain ⟨q, rfl⟩ := witness
  rw [Int.mul_ediv_cancel _ (by omega : k ≠ 0)]

end NativeProof.Derivation
