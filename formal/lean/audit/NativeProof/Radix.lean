import audit.NativeProof.Derivation

namespace NativeProof.Radix

/-- A shortest unsigned encoding, reading the least significant digit first. -/
inductive Word (r : Int) (cell : Int → Int) : Int → Int → Nat → Prop where
  | last {i v} (lo : 0 ≤ v) (hi : v < r) (digit : cell i = v) : Word r cell i v 1
  | more {i v n} (large : r ≤ v) (digit : cell i = r + v % r)
      (tail : Word r cell (i+1) (v/r) n) : Word r cell i v (n+1)

/-- The first k marked digits need not consume the whole value. The prefix
can have a different underlying integer from the shortest encoding. -/
inductive Marked (r marker : Int) (cell : Int → Int) : Int → Int → Nat → Prop where
  | nil {i v} : Marked r marker cell i v 0
  | cons {i v k} (digit : cell i = marker + v % r)
      (tail : Marked r marker cell (i+1) (v/r) k) : Marked r marker cell i v (k+1)

theorem width_positive (word : Word r cell i v n) : 0 < n := by cases word <;> omega

theorem first_positive (rlo : 2 ≤ r) (word : Word r cell i v n) (pos : 0 < v) : 0 < cell i := by
  cases word with
  | last _ _ digit => omega
  | more large digit _ =>
    have := Int.emod_nonneg v (by omega : r ≠ 0)
    omega

theorem first_one (rlo : 2 ≤ r) (word : Word r cell i 1 n) : cell i = 1 := by
  cases word with
  | last _ _ digit => exact digit
  | more large _ _ => omega

/-- The three implications emitted by the terminal-byte selector apply to
every byte position, arbitrary marked values and every radix at least two. -/
theorem observed (hr : 2 ≤ r) (hm : r ≤ marker)
    (word : Word r cell i v n) (marked : Marked r marker cell i low k) :
    k < n ∧ (0 < k → 0 < cell (i+k)) ∧
      (0 < k → v < 2*r^k → cell (i+k) = 1) := by
  induction marked generalizing v n with
  | nil => exact ⟨width_positive word, by omega, by omega⟩
  | @cons i low k digit tail ih =>
    cases word with
    | last _ small atCell =>
      have := Int.emod_nonneg low (by omega : r ≠ 0)
      omega
    | @more _ _ m large atCell child =>
      have hq := Int.le_ediv_iff_mul_le (a := 1) (b := v) (by omega : 0 < r)
      have positive : 0 < v/r := by have := hq.mpr (by simpa using large); omega
      obtain ⟨width,next,one⟩ := ih child
      have loc : i+(↑(k+1 : Nat) : Int) = (i+1)+(k : Int) := by omega
      rw [loc]
      refine ⟨by omega, ?_, ?_⟩
      · intro _
        cases k with
        | zero => simpa using first_positive hr child positive
        | succ k => exact next (by omega)
      · intro _ small
        have h : v/r < 2*r^k := (Int.ediv_lt_iff_lt_mul (by omega)).2
          (by simpa [Int.pow_succ, Int.mul_assoc] using small)
        cases k with
        | zero =>
          simp only [Int.pow_zero, Int.mul_one] at h
          have q : v/r = 1 := by omega
          rw [q] at child
          simpa using first_one hr child
        | succ k => exact one (by omega) h

/-- Rebuild the shortest word when the observed terminal cell contains the
remaining quotient and no unnecessary zero was appended. -/
theorem complete (hr : 2 ≤ r) (marked : Marked r r cell i v k) (vlow : 0 ≤ v)
    (read : cell (i+k) = v / r^k) (cap : v/r^k < r)
    (minimal : 0 < k → 0 < v/r^k) : Word r cell i v (k+1) := by
  induction marked with
  | nil =>
    simp at read cap
    exact .last vlow cap read
  | @cons i v k digit tail ih =>
    have hpos : 0 < r^k := Int.pow_pos (by omega)
    have hrp : 0 < r^(k+1) := Int.pow_pos (by omega)
    have tailQuot : v/r/r^k = v/r^(k+1) := by
      rw [Int.ediv_ediv_of_nonneg (by omega), Int.pow_succ']
    have positive := minimal (by omega)
    have threshold : r^(k+1) ≤ v := by
      have := (Int.le_ediv_iff_mul_le (a := 1) hrp).mp (by omega : 1 ≤ v / r^(k+1))
      simpa using this
    have large : r ≤ v := by
      have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ r^k by omega) (by omega : 0 ≤ r)
      rw [Int.pow_succ] at threshold
      simp at h
      omega
    apply Word.more large digit
    apply ih (Int.ediv_nonneg vlow (by omega))
    · rw [tailQuot, ← read]
      congr 1
      omega
    · simpa [tailQuot] using cap
    · intro _
      simpa [tailQuot] using positive

theorem marked_congr (p : Marked r marker old i v k)
    (agreement : ∀ j : Nat, j < k → old (i+j) = fresh (i+j)) : Marked r marker fresh i v k := by
  induction p with
  | nil => exact .nil
  | @cons i v k digit tail ih =>
    constructor
    · have h := agreement 0 (by omega)
      simp at h
      exact h.symm.trans digit
    · apply ih
      intro j inside
      have h := agreement (j+1) (by omega)
      simpa [Int.add_assoc,Int.add_comm (1:Int) _] using h

/-- Adding an arbitrary multiple of the capacity preserves all marked
digits, including when the low part or the multiplier is negative. -/
theorem add_aligned (hr : 0 < r) (p : Marked r m cell i v k) (high : Int) :
    Marked r m cell i (v+high*r^k) k := by
  induction p with
  | nil => exact .nil
  | @cons i v k digit tail ih =>
    rw [Int.pow_succ, ← Int.mul_assoc]
    apply Marked.cons
    · simpa using digit
    · simpa [Int.add_mul_ediv_right _ _ (show r ≠ 0 by omega)] using ih

/-- Random access to a proved marked prefix follows its actual quotient
recurrence for any (even negative) integer source value. -/
theorem marked_at (hr : 0 < r) (p : Marked r marker cell i v k) (j : Nat) (inside : j < k) :
    cell (i+j) = marker + (v / r^j) % r := by
  induction p generalizing j with
  | nil => omega
  | @cons i v k digit tail ih =>
    cases j with
    | zero => simpa using digit
    | succ j =>
      have h := ih j (by omega)
      rw [Int.ediv_ediv_of_nonneg (by omega), ← Int.pow_succ'] at h
      simpa [Int.add_assoc,Int.add_comm (1:Int) _] using h

theorem word_congr (word : Word r old i v n)
    (agree : ∀ j : Nat, j < n → old (i+j) = fresh (i+j)) : Word r fresh i v n := by
  induction word with
  | @last i v lo hi digit =>
    have h := agree 0 (by decide)
    simp at h
    exact .last lo hi (h.symm.trans digit)
  | @more i v n large digit tail ih =>
    have h := agree 0 (by omega)
    simp at h
    apply Word.more large (h.symm.trans digit)
    apply ih
    intro j bound
    simpa [Int.add_assoc,Int.add_comm (1:Int) _] using agree (j+1) (by omega)

end NativeProof.Radix
