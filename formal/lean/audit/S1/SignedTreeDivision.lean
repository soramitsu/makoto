import SignedTreeSyntax

/-! A successful signed division produces a word even though its emitted
obligation checks just the operand pair. The MIN / -1 exclusion also applies
to remainder, whose mathematical result alone would fit. -/
namespace Makoto.S1.SignedTree
open SignedScale (Word)

theorem quotient_word {x y : Int} (a : Word x) (d : Divisor x y) : Word (x.tdiv y) := by
  unfold Word at *
  by_cases edge : x = -9223372036854775808
  · by_cases one : y = 1
    · simpa [one] using a
    have yy : 1 < y.natAbs := by unfold Divisor at d; omega
    have pos : 0 < x.natAbs := by omega
    have lt := Nat.div_lt_self pos yy
    change Nat.div x.natAbs y.natAbs < x.natAbs at lt
    rw [← Int.natAbs_tdiv] at lt
    omega
  have small := Int.natAbs_tdiv_le_natAbs x y
  omega

theorem remainder_word {x y : Int} (b : Word y) (d : Divisor x y) : Word (x.tmod y) := by
  unfold Word at *
  have yy : 0 < y.natAbs := by unfold Divisor at d; omega
  have lt := Nat.mod_lt x.natAbs yy
  rw [← Int.natAbs_tmod] at lt
  omega

def Typed (m : Nat) (h : Nat → Int) := ∀ i < m, Word (h i)

theorem Typed.next {m : Nat} {h : Nat → Int} {ns : Nat → Nat} {o : Op}
    (t : Typed m h) (fit : Word (o.value ns h)) : Typed (m+1) (advance ns h m o) := by
  intro i lt
  unfold advance
  split
  · exact fit
  · exact t i (by omega)

end Makoto.S1.SignedTree
