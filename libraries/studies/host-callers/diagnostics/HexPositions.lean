import Std

/- The previous hex::encode postcondition quantifies over input bytes.
   The new one quantifies over output digits. Model the reads as arbitrary
   integer functions. Both propositions read them only in the ranges
   required by the unchanged length condition. The alphabet can be any
   function of the nibble, including either capitalization. -/
namespace HexPositions

def encoded (input digit : Int → Int) (i : Int) : Int :=
  let n := input (i / 2)
  if i % 2 = 0 then digit (n / 16) else digit (n % 16)

theorem exact (length : Int) (input output digit : Int → Int) :
    (∀ i : Int, 0 ≤ i ∧ i < length →
      output (2 * i) = digit (input i / 16) ∧
      output (2 * i + 1) = digit (input i % 16)) ↔
    (∀ j : Int, 0 ≤ j ∧ j < 2 * length →
      output j = encoded input digit j) := by
  constructor
  · intro pairs j hj
    have h := pairs (j / 2) (by omega)
    unfold encoded
    dsimp
    split
    · exact (congrArg output (show j = 2 * (j / 2) by omega)).trans h.1
    · exact (congrArg output (show j = 2 * (j / 2) + 1 by omega)).trans h.2
  · intro digits i hi
    have even := digits (2 * i) (by omega)
    have odd := digits (2 * i + 1) (by omega)
    constructor
    · simpa only [encoded, show 2 * i / 2 = i by omega,
        show 2 * i % 2 = 0 by omega, if_pos rfl] using even
    · simpa only [encoded, show (2 * i + 1) / 2 = i by omega,
        if_neg (show (2 * i + 1) % 2 ≠ 0 by omega)] using odd

end HexPositions
#print axioms HexPositions.exact
