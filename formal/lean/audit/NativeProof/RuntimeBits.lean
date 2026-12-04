import audit.NativeProof.RuntimeBitsSource
import Std

namespace NativeProof.RuntimeBits

theorem division (a b : Nat) :
    divide a b = if b = 0 then none else some ((a/b : Nat) : Int) := by
  by_cases hz : b = 0
  · subst b; rfl
  · simp [divide,hz]

/-- For a nonnegative host i128, arithmetic shift agrees with unsigned
shift; the source guard rejects every shift amount at or beyond the width. -/
theorem shifting (a b : Nat) :
    shift a b = if b < 64 then some ((a >>> b : Nat) : Int) else none := by
  by_cases h : b < 64
  · rw [if_pos h]
    unfold shift
    rw [if_neg (by omega)]
    rfl
  · rw [if_neg h]
    unfold shift
    rw [if_pos (by omega)]

private theorem bits_word (a : Nat) (fits : a < 2^64) : bits a = a := by
  have limit : (a : Int) < 2^128 := by omega
  rw [bits,Int.emod_eq_of_lt (by omega) limit]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow fits

private theorem round_trip (x : Nat) (fits : x < 2^64) : fromBits x = (x : Int) := by
  have below : x < 2^127 := by omega
  simp only [fromBits, Nat.and_two_pow_sub_one_of_lt_two_pow fits, if_pos below]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The low mask on both cast operands and on the intermediate result,
the signed cast at 128 bits, and the final rem_euclid all preserve the
exact bitwise intersection on legal 64-bit machine operands. -/
theorem masking (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    mask a b = ((a &&& b : Nat) : Int) := by
  rw [mask,bits_word a ha,bits_word b hb]
  exact round_trip _ (Nat.lt_of_le_of_lt Nat.and_le_left ha)

theorem shift_direction : shift 8 1 = some 4 ∧ wrongShift 8 1 = some 16 := by decide

end NativeProof.RuntimeBits
