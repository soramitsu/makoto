import Std

/-! Independent semantics of an A3 witness. Column zero is the constant.
A row is total so that the empty list of variable assignments is included. -/
namespace NativeProof

abbrev Row := Nat → Int
abbrev WeightedRows := List (Nat × Row)

def dot (row : Row) (column : Nat) : List Int → Int
  | [] => 0
  | x :: xs => row column * x + dot row (column+1) xs

def value (row : Row) (xs : List Int) : Int := row 0 + dot row 1 xs

def weighted : WeightedRows → Row
  | [], _ => 0
  | (weight, row) :: rest, col => (weight : Int) * row col + weighted rest col

theorem dot_add (a b : Row) (col : Nat) (xs : List Int) :
    dot (fun j => a j + b j) col xs = dot a col xs + dot b col xs := by
  induction xs generalizing col with
  | nil => simp [dot]
  | cons x xs ih => simp only [dot, ih, Int.add_mul]; omega

theorem dot_mul (w : Int) (a : Row) (col : Nat) (xs : List Int) :
    dot (fun j => w * a j) col xs = w * dot a col xs := by
  induction xs generalizing col with
  | nil => simp [dot]
  | cons x xs ih => simp [dot, ih, Int.mul_add, Int.mul_assoc]

theorem dot_zero (a : Row) (col : Nat) (xs : List Int)
    (h : ∀ i, col ≤ i → i < col + xs.length → a i = 0) : dot a col xs = 0 := by
  induction xs generalizing col with
  | nil => rfl
  | cons x xs ih =>
    change a col * x + dot a (col+1) xs = 0
    rw [h col (by omega) (by simp), ih (col+1)]
    · simp
    · intro i hlo hhi
      apply h i (by omega)
      simp only [List.length_cons]
      omega

theorem weighted_nonneg (rs : WeightedRows) (xs : List Int)
    (h : ∀ p ∈ rs, 0 ≤ value p.2 xs) : 0 ≤ value (weighted rs) xs := by
  induction rs with
  | nil => simp [value, weighted, dot_zero (fun _ => 0) 1 xs (by simp)]
  | cons p rs ih =>
    obtain ⟨w, r⟩ := p
    have hr := h (w,r) (by simp)
    have ht := ih (by intro p hp; exact h p (List.mem_cons_of_mem _ hp))
    have hw : 0 ≤ (w : Int) * value r xs := Int.mul_nonneg (by omega) hr
    change 0 ≤ (w : Int) * r 0 + weighted rs 0 +
      dot (fun c => (w : Int) * r c + weighted rs c) 1 xs
    rw [dot_add, dot_mul]
    simp only [value, Int.mul_add] at hw ht
    omega

/-- The two unsigned u64 words supplied by kernel.rs are little-endian by
significance. The sign chooses which accumulator in kernel.mkt is updated. -/
structure Cell where
  negative : Bool
  lo : Nat
  hi : Nat

def Cell.magnitude (c : Cell) : Nat := c.lo + 2^64 * c.hi
def Cell.integer (c : Cell) : Int :=
  if c.negative then -(c.magnitude : Int) else c.magnitude

def transport (z : Int) : Cell :=
  ⟨decide (z < 0), z.natAbs % 2^64, z.natAbs / 2^64⟩

theorem transport_exact (z : Int) : (transport z).integer = z := by
  have hmag : (transport z).magnitude = z.natAbs := Nat.mod_add_div _ _
  unfold Cell.integer
  rw [hmag]
  cases z with
  | ofNat n => simp [transport, Int.not_lt.mpr (Int.natCast_nonneg n)]
  | negSucc n =>
    change (if decide (Int.negSucc n < 0) then -((n+1 : Nat) : Int) else ((n+1 : Nat) : Int)) = Int.negSucc n
    simp [Int.negSucc_eq]

abbrev Wire := List (Nat × (Nat → Cell))

def decoded (rs : Wire) : WeightedRows := rs.map fun p => (p.1, fun j => (p.2 j).integer)

def subtotal (negative : Bool) : Wire → Nat → Nat
  | [], _ => 0
  | (w, row) :: rest, col =>
    (if (row col).negative = negative then w * (row col).magnitude else 0) + subtotal negative rest col

theorem column_subtotals (rs : Wire) (j : Nat) :
    weighted (decoded rs) j = (subtotal false rs j : Int) - (subtotal true rs j : Int) := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    obtain ⟨w, row⟩ := p
    change (w : Int) * (row j).integer + weighted (decoded rs) j = _
    rw [ih]
    cases sign : (row j).negative <;>
      simp [subtotal, Cell.integer, sign, Int.natCast_add, Int.natCast_mul, Int.mul_neg] <;> omega

/-- The constant column requires a strict inequality. Variable columns use equality.
The test visits every supplied variable column, including on a constant-only input. -/
def check (rs : Wire) (count : Nat) : Bool :=
  decide (subtotal false rs 0 < subtotal true rs 0) &&
    (List.range count).all fun j => decide (subtotal false rs (j+1) = subtotal true rs (j+1))

theorem check_sound (rs : Wire) (xs : List Int) (accepted : check rs xs.length = true) :
    ¬ (∀ p ∈ decoded rs, 0 ≤ value p.2 xs) := by
  intro h
  have total := weighted_nonneg (decoded rs) xs h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at accepted
  obtain ⟨negative, cancel⟩ := accepted
  have dz : dot (weighted (decoded rs)) 1 xs = 0 := by
    apply dot_zero
    intro i hlo hhi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    change weighted (decoded rs) (j+1) = 0
    rw [column_subtotals, cancel j (by omega), Int.sub_self]
  simp only [value, dz, Int.add_zero, column_subtotals] at total
  omega

end NativeProof
