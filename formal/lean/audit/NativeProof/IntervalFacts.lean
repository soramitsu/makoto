import audit.NativeProof.IntervalExpression

namespace NativeProof.IntervalArithmetic

abbrev Store := Nat → Interval

def Consistent (v : Nat → Int) (s : Store) := ∀ i, Contains (s i) (v i)

def updateAt (s : Store) (id : Nat) (interval : Interval) : Store :=
  fun i => if i = id then intersection (s i) interval else s i

theorem updateAt_valid (v : Nat → Int) (s : Store) (id : Nat) (interval : Interval)
    (good : Consistent v s) (value : Contains interval (v id)) : Consistent v (updateAt s id interval) := by
  intro i
  by_cases h : i = id
  · subst i
    simpa [updateAt] using intersection_contains (good _) value
  · simpa [updateAt, h] using good i

def amendLeft (right : Interval) (delta : Int) (equal : Bool) : Interval :=
  ⟨if equal then right.lo else none, right.hi.bind (fun n => checked (n - delta))⟩

def amendRight (left : Interval) (delta : Int) (equal : Bool) : Interval :=
  ⟨left.lo.bind (fun n => checked (n + delta)), if equal then left.hi else none⟩

theorem amended_valid (left right : Interval) (x y delta : Int) (equal : Bool)
    (hx : Contains left x) (hy : Contains right y) (ordered : x + delta ≤ y)
    (eq : equal = true → x = y) :
    Contains (amendLeft right delta equal) x ∧ Contains (amendRight left delta equal) y := by
  constructor <;> constructor
  · intro n hn
    cases equal
    · simp [amendLeft] at hn
    · rw [eq rfl]
      exact hy.1 n hn
  · intro n hn
    cases lim : right.hi with
    | none => simp [amendLeft, lim] at hn
    | some u =>
      have := hy.2 _ lim
      have := checked_value (u-delta) n (by simpa [amendLeft, lim] using hn)
      omega
  · intro n hn
    cases lim : left.lo with
    | none => simp [amendRight, lim] at hn
    | some l =>
      have := hx.1 _ lim
      have := checked_value (l+delta) n (by simpa [amendRight, lim] using hn)
      omega
  · intro n hn
    cases equal
    · simp [amendRight] at hn
    · rw [← eq rfl]
      exact hx.2 n hn

def FactOp.holds (x y : Int) : FactOp → Prop
  | .le => x ≤ y | .lt => x < y | .ge => y ≤ x | .gt => y < x
  | .equal => x = y | .unequal => x ≠ y

def observe (s : Store) (op : FactOp) (a b : Nat) : Store := Id.run do
  let some (swap, delta, equal) := observation op | return s
  let (l,r) := if swap then (b,a) else (a,b)
  let left := s l
  let right := s r
  return updateAt (updateAt s l (amendLeft right delta equal)) r (amendRight left delta equal)

private theorem step_valid {v : Nat → Int} {s : Store} (good : Consistent v s)
    (l r : Nat) (delta : Int) (equal : Bool) (bound : v l + delta ≤ v r)
    (eq : equal = true → v l = v r) :
    Consistent v (updateAt (updateAt s l (amendLeft (s r) delta equal)) r (amendRight (s l) delta equal)) := by
  obtain ⟨lo, hi⟩ := amended_valid _ _ _ _ _ _ (good l) (good r) bound eq
  exact updateAt_valid _ _ _ _ (updateAt_valid _ _ _ _ good lo) hi

theorem observation_sound (v : Nat → Int) (s : Store) (good : Consistent v s)
    (op : FactOp) (a b : Nat) (fact : op.holds (v a) (v b)) : Consistent v (observe s op a b) := by
  cases op <;> simp only [observe, observation, Id.run, Bool.false_eq_true, ↓reduceIte, FactOp.holds] at *
  all_goals first | exact good | apply step_valid good <;> (try simp_all) <;> omega

theorem scan_sound (v : Nat → Int) (s : Store) (good : Consistent v s)
    (facts : List (FactOp × Nat × Nat)) (valid : ∀ f ∈ facts, f.1.holds (v f.2.1) (v f.2.2)) :
    Consistent v (facts.foldl (fun state f => observe state f.1 f.2.1 f.2.2) s) := by
  induction facts generalizing s with
  | nil => exact good
  | cons f fs ih =>
    exact ih _ (observation_sound v s good _ _ _ (valid f (by simp)))
      (fun a ha => valid a (by simp [ha]))

/-- A read outside an established full element domain returns the source's
default value. This includes sequences whose known length is smaller than
a literal upper bound from a forall premise. -/
theorem bounded_read (s : List Int) (r : Interval) (upper index : Int)
    (covers : Makoto.Seq.len s ≤ upper)
    (inside : ∀ i, 0 ≤ i → i < upper → Contains r (Makoto.Seq.get s i)) :
    Contains (hull r (exact 0)) (Makoto.Seq.get s index) := by
  apply hull_contains
  by_cases low : index < 0
  · rw [Makoto.Seq.get_of_neg _ low]
    exact Or.inr ((exact_iff _ _).mpr rfl)
  · by_cases high : Makoto.Seq.len s ≤ index
    · rw [Makoto.Seq.get_of_len_le _ high]
      exact Or.inr ((exact_iff _ _).mpr rfl)
    · exact Or.inl (inside _ (by omega) (by omega))

end NativeProof.IntervalArithmetic
