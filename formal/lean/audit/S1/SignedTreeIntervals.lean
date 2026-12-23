import SignedTreeDivision

/-! Integer interval enclosures used by the signed-ranges preparation.
These lemmas assume established operand bounds. They apply to successful
arithmetic in the native interval pass, which declines intervals crossing
zero and any corner calculation that does not fit its working type. -/
namespace Makoto.S1.SignedTree

variable {x y l h a b : Int}

private theorem denominator_order (num : 0 ≤ x) (pos : 0 < a) (ord : a ≤ b) :
    x.tdiv b ≤ x.tdiv a := by
  have low := Int.tdiv_nonneg num (show 0 ≤ a by omega)
  have high := Int.tdiv_nonneg num (show 0 ≤ b by omega)
  have mags : (x.tdiv b).natAbs ≤ (x.tdiv a).natAbs := by
    rw [Int.natAbs_tdiv,Int.natAbs_tdiv]
    exact Nat.div_le_div_left (by omega : a.natAbs ≤ b.natAbs) (by omega)
  omega

private theorem positive_envelope (x : Int) (pos : 0 < a) (ay : a ≤ y) (yb : y ≤ b) :
    min (x.tdiv a) (x.tdiv b) ≤ x.tdiv y ∧ x.tdiv y ≤ max (x.tdiv a) (x.tdiv b) := by
  by_cases num : 0 ≤ x
  · have low := denominator_order num (show 0 < y by omega) yb
    have high := denominator_order num pos ay
    omega
  have neg : 0 ≤ -x := by omega
  have low := denominator_order neg (show 0 < y by omega) yb
  have high := denominator_order neg pos ay
  rw [Int.neg_tdiv,Int.neg_tdiv] at low high
  omega

private theorem envelope (x : Int) (off : 0 < a ∨ b < 0) (ay : a ≤ y) (yb : y ≤ b) :
    min (x.tdiv a) (x.tdiv b) ≤ x.tdiv y ∧ x.tdiv y ≤ max (x.tdiv a) (x.tdiv b) := by
  rcases off with pos | neg
  · exact positive_envelope x pos ay yb
  have bound := positive_envelope x (show 0 < -b by omega)
    (show -b ≤ -y by omega) (show -y ≤ -a by omega)
  simp only [Int.tdiv_neg] at bound
  omega

/-- Four corners suffice, even when the dividend interval straddles zero. -/
theorem quotient_bounds (lx : l ≤ x) (xh : x ≤ h) (ay : a ≤ y) (yb : y ≤ b)
    (off : 0 < a ∨ b < 0) :
    min (min (l.tdiv a) (l.tdiv b)) (min (h.tdiv a) (h.tdiv b)) ≤ x.tdiv y ∧
    x.tdiv y ≤ max (max (l.tdiv a) (l.tdiv b)) (max (h.tdiv a) (h.tdiv b)) := by
  have left := envelope l off ay yb
  have right := envelope h off ay yb
  rcases off with pos | neg
  · have y0 : 0 < y := by omega
    have low := Int.tdiv_le_tdiv y0 lx
    have high := Int.tdiv_le_tdiv y0 xh
    omega
  have y0 : 0 < -y := by omega
  have low := Int.tdiv_le_tdiv y0 lx
  have high := Int.tdiv_le_tdiv y0 xh
  rw [Int.tdiv_neg,Int.tdiv_neg] at low high
  omega

/-- Remainder inherits the dividend's sign. Its magnitude cannot exceed
the dividend and is strictly smaller than the nonzero divisor. -/
theorem remainder_bounds (lx : l ≤ x) (xh : x ≤ h) (ay : a ≤ y) (yb : y ≤ b)
    (off : 0 < a ∨ b < 0) :
    let m : Int := ↑(max a.natAbs b.natAbs) - 1
    max (min l 0) (-m) ≤ x.tmod y ∧ x.tmod y ≤ min (max h 0) m := by
  have small := Nat.mod_le x.natAbs y.natAbs
  have strict := Nat.mod_lt x.natAbs (show 0 < y.natAbs by omega)
  rw [← Int.natAbs_tmod] at small strict
  have cap : y.natAbs ≤ max a.natAbs b.natAbs := by omega
  by_cases num : 0 ≤ x
  · have pos := Int.tmod_nonneg y num
    omega
  have neg := Int.tmod_nonneg y (show 0 ≤ -x by omega)
  rw [Int.neg_tmod] at neg
  omega

end Makoto.S1.SignedTree
