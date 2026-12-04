import Makoto.NativeLoops

/-! AArch64 copy and the checked scalar byte loop on non-overlapping loans. -/
namespace Norito.Native.TextCopy
open Makoto.NativeLoops.Suffix

theorem scalar_eq_memcpy {Byte : Type} (m : Nat → Byte) (s d n : Nat)
    (separate : s+n ≤ d ∨ d+n ≤ s) : copy m s d n = move m s d n := by
  induction n generalizing m s d with
  | zero => funext i; simp [copy, move]; omega
  | succ n ih =>
    rw [copy, ih (put m d (m s)) (s+1) (d+1) (by omega)]
    funext i
    simp only [move, put]
    split <;> rename_i h
    · have h1 : d ≤ i ∧ i < d+(n+1) := by omega
      rw [if_pos h1, if_neg (by omega : s+1+(i-(d+1)) ≠ d)]
      congr 1
      omega
    · split <;> split <;> simp_all <;> try omega
      all_goals try (congr 1 <;> omega)

end Norito.Native.TextCopy
