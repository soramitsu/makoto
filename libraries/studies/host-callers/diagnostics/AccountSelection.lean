import Lean

/- Independent interpretation of the two recursive predicates used by
   certified_outputs::selected. The length guard limits reads of the byte
   function to the declared account prefix, including in a longer buffer. -/
namespace AccountSelection

abbrev Bytes := Nat → BitVec 8

def sameKey (keys key : Bytes) (slot : Nat) : Nat → Prop
  | 0 => True
  | n + 1 => sameKey keys key slot n ∧ keys (slot * 32 + n) = key n

def absent (keys key : Bytes) : Nat → Nat → Prop
  | _, 0 => True
  | first, remaining + 1 =>
      ¬ sameKey keys key first 32 ∧ absent keys key (first + 1) remaining

def selected (keys key : Bytes) (len count : Nat) : Prop :=
  count ≤ 128 ∧ count * 32 ≤ len ∧ ¬ absent keys key 0 count

theorem sameKey_iff (keys key : Bytes) (slot n : Nat) :
    sameKey keys key slot n ↔ ∀ j < n, keys (slot * 32 + j) = key j := by
  induction n with
  | zero => simp [sameKey]
  | succ n ih =>
    rw [sameKey, ih]
    constructor
    · rintro ⟨prev, last⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact prev j h
      · exact last
    · intro h
      exact ⟨fun j hj => h j (by omega), h n (by omega)⟩

theorem found_iff (keys key : Bytes) (first count : Nat) :
    ¬ absent keys key first count ↔
      ∃ i, first ≤ i ∧ i < first + count ∧ ∀ j < 32, keys (i * 32 + j) = key j := by
  induction count generalizing first with
  | zero =>
    simp only [absent, Nat.add_zero]
    constructor
    · exact fun h => False.elim (h trivial)
    · rintro ⟨i, lo, hi, _⟩
      omega
  | succ n ih =>
    rw [absent, sameKey_iff]
    constructor
    · intro h
      by_cases here : ∀ j < 32, keys (first * 32 + j) = key j
      · exact ⟨first, by omega, by omega, here⟩
      · obtain ⟨i, lo, hi, eq⟩ := (ih (first + 1)).mp (fun tail => h ⟨here, tail⟩)
        exact ⟨i, by omega, by omega, eq⟩
    · rintro ⟨i, lo, hi, eq⟩ ⟨miss, tail⟩
      rcases Nat.eq_or_lt_of_le lo with rfl | later
      · exact miss eq
      · exact (ih (first + 1)).mpr ⟨i, by omega, by omega, eq⟩ tail

theorem selected_iff (keys key : Bytes) (len count : Nat) :
    selected keys key len count ↔
      count ≤ 128 ∧ count ≤ len / 32 ∧
        ∃ i < count, ∀ j < 32, i * 32 + j < len ∧ keys (i * 32 + j) = key j := by
  rw [selected, found_iff]
  constructor
  · rintro ⟨bounded, fits, i, _, hi, eq⟩
    exact ⟨bounded, by omega, i, by omega, fun j hj => ⟨by omega, eq j hj⟩⟩
  · rintro ⟨bounded, fits, i, hi, eq⟩
    exact ⟨bounded, by omega, i, by omega, by omega, fun j hj => (eq j hj).2⟩

end AccountSelection
