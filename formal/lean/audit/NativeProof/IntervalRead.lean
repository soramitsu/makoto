import audit.NativeProof.IntervalReadSource

namespace NativeProof.IntervalRead
open IntervalArithmetic Makoto.Seq

/-- The source iterates the half-open slice of literal cells. A reversed
slice contributes no cells. The indices describe the sequence of visited
positions independently of the cost of computing each cell enclosure. -/
def positions (n : Nat) (idx : Interval) := List.range' (first n idx) (last n idx - first n idx)

theorem selected (n : Nat) (idx : Interval) (i : Int) (hi : Contains idx i)
    (inside : 0 ≤ i ∧ i < n) : i.toNat ∈ positions n idx := by
  have lower : first n idx ≤ i.toNat := by
    rcases idx with ⟨l,u⟩
    cases l with
    | none => simp [first, clip]; omega
    | some l =>
      have := hi.1 l rfl
      simp only [first, clip, Option.getD_some]
      omega
  have upper : i.toNat < last n idx := by
    rcases idx with ⟨l,u⟩
    cases u with
    | none => simp [last, clip]; omega
    | some u =>
      have := hi.2 u rfl
      cases ok : checked (u+1) with
      | none => simp [last, clip, ok]; omega
      | some h =>
        have := checked_value _ _ ok
        simp [last, clip, ok]
        omega
  simp only [positions, List.mem_range'_1]
  omega

theorem missing (n : Nat) (idx : Interval) (i : Int) (hi : Contains idx i)
    (outside : i < 0 ∨ (n : Int) ≤ i) : seed n idx = some (exact 0) := by
  rcases idx with ⟨l,u⟩
  cases l <;> cases u <;> simp_all [Contains, seed, mayMiss] <;> omega

def addCell (sofar : Option Interval) (cell : Interval) : Option Interval :=
  some (sofar.elim cell (fun previous => hull previous cell))

private theorem added (previous : Option Interval) (cell : Interval) (x : Int)
    (admitted : (∃ r, previous = some r ∧ Contains r x) ∨ Contains cell x) :
    ∃ r, addCell previous cell = some r ∧ Contains r x := by
  cases previous with
  | none => simpa [addCell] using admitted
  | some p =>
    refine ⟨_,rfl, hull_contains _ _ _ ?_⟩
    simpa using admitted

private theorem folded (cells : List Interval) (initial : Option Interval) (x : Int)
    (witness : (∃ r, initial = some r ∧ Contains r x) ∨ ∃ c ∈ cells, Contains c x) :
    ∃ r, cells.foldl addCell initial = some r ∧ Contains r x := by
  induction cells generalizing initial with
  | nil => simpa using witness
  | cons c cs ih =>
    apply ih
    rcases witness with old | ⟨cell, member, h⟩
    · exact Or.inl (added initial c x (Or.inl old))
    · rcases List.mem_cons.mp member with same | tail
      · exact Or.inl (added initial c x (Or.inr (same ▸ h)))
      · exact Or.inr ⟨cell,tail,h⟩

def literal (n : Nat) (idx : Interval) (bounds : Nat → Interval) : Interval :=
  (((positions n idx).map bounds).foldl addCell (seed n idx)).getD unknown

theorem literal_read (s : List Int) (idx : Interval) (bounds : Nat → Interval) (i : Int)
    (index_ok : Contains idx i)
    (cells : ∀ k < s.length, Contains (bounds k) (get s k)) :
    Contains (literal s.length idx bounds) (get s i) := by
  have w : (∃ r, seed s.length idx = some r ∧ Contains r (get s i)) ∨
      ∃ c ∈ (positions s.length idx).map bounds, Contains c (get s i) := by
    by_cases inside : 0 ≤ i ∧ i < (s.length : Int)
    · refine Or.inr ⟨bounds i.toNat, List.mem_map.mpr ⟨i.toNat, selected _ _ _ index_ok inside, rfl⟩, ?_⟩
      simpa [Int.toNat_of_nonneg inside.1] using cells i.toNat (by omega)
    · have out : i < 0 ∨ (s.length : Int) ≤ i := by omega
      refine Or.inl ⟨exact 0, missing _ _ _ index_ok out, (exact_iff _ _).mpr ?_⟩
      rcases out with below | above
      · exact get_of_neg s below
      · exact get_of_len_le s above
  obtain ⟨r, eq, ok⟩ := folded _ _ _ w
  simpa [literal, eq] using ok

end NativeProof.IntervalRead
