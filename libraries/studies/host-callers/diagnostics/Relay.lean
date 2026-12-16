import Lean

/- Model of soranet_kem::nonzero after the relay has copied 1,088 bytes.
   Assume the provider selected width 1,088 and that the copy satisfies
   the published slice relation. This model checks the Boolean decision. -/
namespace Relay

abbrev Bytes := Nat → BitVec 8

def accumulated (data : Bytes) : Nat → BitVec 8
  | 0 => 0
  | i + 1 => accumulated data i ||| data i

theorem zero_iff (data : Bytes) (n : Nat) :
    accumulated data n = 0#8 ↔ ∀ i < n, data i = 0#8 := by
  induction n with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [accumulated, BitVec.or_eq_zero_iff, ih]
    constructor
    · rintro ⟨previous, last⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact previous i h
      · exact last
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

def accepted (kem : Bytes) (len : Nat) : Prop :=
  1302 ≤ len ∧ accumulated kem 1088 ≠ 0#8

theorem accepted_iff (msg kem : Bytes) (len : Nat)
    (copied : 1302 ≤ len → ∀ i < 1088, kem i = msg (214 + i)) :
    accepted kem len ↔ 1302 ≤ len ∧ ∃ j, 214 ≤ j ∧ j < 1302 ∧ msg j ≠ 0#8 := by
  unfold accepted
  rw [Ne, zero_iff]
  constructor
  · rintro ⟨size, nonzero⟩
    refine ⟨size, ?_⟩
    apply Classical.byContradiction
    intro missing
    apply nonzero
    intro i hi
    rw [copied size i hi]
    exact Classical.byContradiction fun nz => missing ⟨214 + i, by omega, by omega, nz⟩
  · rintro ⟨size, j, lo, hi, nz⟩
    refine ⟨size, fun zero => nz ?_⟩
    have eq := zero (j - 214) (by omega)
    rwa [copied size _ (by omega), Nat.add_sub_of_le lo] at eq

end Relay
