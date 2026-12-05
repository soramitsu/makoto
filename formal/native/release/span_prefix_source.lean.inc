import NoritoRadix

namespace Norito.Release.SpanPrefix
open Makoto.Seq MakotoPkg.m_payload NativeProof.GeneratedRadix
open NativeProof.FrameFootprint (Domain)
open NativeProof.Radix (Word)

/-- Number of base-128 digits in the shortest unsigned little-endian word. -/
def groups (n : Nat) : Nat :=
  if h : n < 128 then 1 else 1 + groups (n/128)
termination_by n
decreasing_by omega

def width (compact : Bool) (n : Nat) : Nat := if compact then groups n else 8

/-- The low seven bits with the continuation marker, or one little-endian octet. -/
def digit (compact : Bool) (n j : Nat) : Nat :=
  if compact then n / 128^j % 128 + (if j+1 < groups n then 128 else 0)
  else n / 256^j % 256

theorem groups_pos (n : Nat) : 0 < groups n := by
  rw [groups]
  split <;> omega

theorem groups_source (n : Nat) : sf_groups (n : Int) = (groups n : Int) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [width_equation _ (by omega), groups]
    by_cases small : n < 128
    · have h : (n : Int) < 128 := by omega
      simp [small,h]
    · have h : ¬ (n : Int) < 128 := by omega
      rw [if_neg h, dif_neg small, Int.natCast_add, ← ih (n/128) (by omega)]
      rfl

theorem groups_range (n k : Nat) (pos : 0 < k)
    (lo : k=1 ∨ 128^(k-1) ≤ n) (hi : n < 128^k) : groups n = k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have small : n < 128 := by simpa using hi
      rw [groups, dif_pos small]
    | succ k =>
      have lower : 128^(k+1) ≤ n := by simpa using lo
      have powerPos : 0 < 128^k := Nat.pow_pos (by decide)
      have big : ¬ n < 128 := by rw [Nat.pow_succ] at lower; omega
      have dLo : 128^k ≤ n/128 := (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [Nat.pow_succ] using lower)
      have dHi : n/128 < 128^(k+1) := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using hi)
      rw [groups, dif_neg big, ih (n/128) (by omega) (Or.inr (by simpa using dLo)) dHi]
      omega

private theorem divNext (n base j : Nat) : n/base/base^j = n/base^(j+1) := by
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ']

private theorem compactWord (xs : List Int) (pos n : Nat)
    (stored : ∀ j, j < groups n → get xs ((pos+j : Nat) : Int) = (digit true n j : Int)) :
    Word 128 (get xs) pos n (groups n) := by
  induction n using Nat.strongRecOn generalizing pos with
  | ind n ih =>
    have first := stored 0 (groups_pos n)
    by_cases small : n < 128
    · have g : groups n = 1 := by rw [groups,dif_pos small]
      rw [g]
      apply Word.last (by omega) (by omega)
      simpa [digit,g,Nat.mod_eq_of_lt small] using first
    · have g : groups n = 1 + groups (n/128) := by rw [groups,dif_neg small]
      have remPos := groups_pos (n/128)
      have tail := ih (n/128) (by omega) (pos+1) (by
        intro j hj
        have step := stored (j+1) (by omega)
        have marker : (j+1+1 < groups n) ↔ (j+1 < groups (n/128)) := by omega
        simpa only [digit,if_true,divNext,marker,show pos+1+j = pos+(j+1) by omega] using step)
      rw [g, Nat.add_comm]
      apply Word.more (by omega) _ (by simpa using tail)
      have more : 1 < groups n := by omega
      simp [digit,more] at first
      omega

private theorem fixedValue (xs : List Int) (pos n k : Nat) (bytes : Domain xs 0 255)
    (fits : pos+k ≤ xs.length) (capacity : n < 256^k)
    (stored : ∀ j, j < k → get xs ((pos+j : Nat) : Int) = ((n/256^j%256 : Nat) : Int)) :
    sf_le_value xs pos k = (n : Int) := by
  induction k generalizing pos n with
  | zero =>
    have zero : n=0 := by simpa using capacity
    change sf_le_value xs pos 0 = (n : Int)
    rw [fixed_equation xs pos 0 bytes (by omega) (by omega) (by unfold len; omega)]
    simp [zero]
  | succ k ih =>
    have nextBound : n/256 < 256^k := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using capacity)
    have next := ih (pos+1) (n/256) (by omega) nextBound (by
      intro j hj
      have h := stored (j+1) (by omega)
      simpa only [divNext,show pos+1+j = pos+(j+1) by omega] using h)
    have first := stored 0 (by omega)
    simp only [Nat.add_zero,Nat.pow_zero,Nat.div_one] at first
    rw [fixed_equation xs pos (k+1 : Nat) bytes (by omega) (by omega) (by unfold len; omega)]
    simp only [Int.natCast_succ,show (k : Int)+1 ≠ 0 by omega,if_false,Int.add_sub_cancel]
    rw [first,show (pos : Int)+1 = ((pos+1 : Nat) : Int) by omega,next]
    omega

theorem sourcePrefix (xs : List Int) (pos n : Nat) (compact : Bool) (bounded : n < 2^64)
    (bytes : Domain xs 0 255) (fits : pos + width compact n ≤ xs.length)
    (stored : ∀ j, j < width compact n → get xs ((pos+j : Nat) : Int) = (digit compact n j : Int)) :
    sf_prefix xs pos ((pos+width compact n : Nat) : Int) compact n := by
  have gPos := groups_pos n
  cases compact with
  | false =>
    have val := fixedValue xs pos n 8 bytes fits (by simpa only [show (256:Nat)^8 = 2^64 by decide] using bounded) stored
    change pos+8 ≤ xs.length at fits
    change sf_le_value xs pos 8 = (n : Int) at val
    change sf_prefix xs pos ((pos+8 : Nat) : Int) false n
    unfold sf_prefix
    exact ⟨⟨⟨by omega,by omega,by unfold len; omega⟩,by omega⟩,
      (by intro h; contradiction),fun _ => ⟨by omega,val⟩⟩
  | true =>
    change pos + groups n ≤ xs.length at fits
    have enc := word_source xs pos n (groups n) (compactWord xs pos n stored) bytes (by omega) (by unfold len; exact_mod_cast fits)
    change sf_prefix xs pos ((pos+groups n : Nat) : Int) true n
    unfold sf_prefix
    exact ⟨⟨⟨by omega,by omega,by unfold len; omega⟩,by omega⟩,
      fun _ => ⟨by omega,enc.1⟩,(by intro h; contradiction)⟩
end Norito.Release.SpanPrefix

#print axioms Norito.Release.SpanPrefix.groups_source
#print axioms Norito.Release.SpanPrefix.groups_range
#print axioms Norito.Release.SpanPrefix.sourcePrefix
