import CompactSignature

/- Model of block_wire::option_matches. The retained prefix has eleven bytes,
   enough for the tag and all ten digits of a u64. The total span can be
   longer. For lengths with two continuation bits the implementation still
   calls the original reader, modeled here by its canonical relation. -/
namespace BlockOption

open CompactSignature

def framed (data : Wire) (len : Nat) : Prop :=
  ∃ n, varBytes data 1 n ∧ n < 2 ^ 64 ∧ groups n ≤ 10 ∧ len = 1 + groups n + n

def norito (data : Wire) (len : Nat) : Prop :=
  ((data 0).val = 0 ∧ len = 1) ∨ ((data 0).val = 1 ∧ framed data len)

def direct (data : Wire) (len : Nat) : Prop :=
  if len = 0 then False
  else if (data 0).val = 0 then len = 1
  else if (data 0).val ≠ 1 then False
  else if len < 2 then False
  else if (data 1).val < 128 then len = 2 + (data 1).val
  else if len < 3 ∨ (data 2).val = 0 then False
  else if (data 2).val < 128 then
    len = 3 + ((data 1).val - 128) + 128 * (data 2).val
  else framed data len

theorem one (data : Wire) (len : Nat) (small : (data 1).val < 128) :
    framed data len ↔ len = 2 + (data 1).val := by
  constructor
  · rintro ⟨n, bytes, _, _, span⟩
    rw [varBytes] at bytes
    split at bytes
    · rename_i h
      rw [groups, if_pos h] at span
      omega
    · omega
  · intro span
    refine ⟨(data 1).val, ?_, by omega, ?_, ?_⟩
    · rw [varBytes, if_pos small]
    · rw [groups, if_pos small]
      decide
    · rw [groups, if_pos small]
      exact span

theorem two (data : Wire) (len : Nat) (lo : 128 ≤ (data 1).val) (hi : (data 2).val < 128) :
    framed data len ↔
      (data 2).val ≠ 0 ∧ len = 3 + ((data 1).val - 128) + 128 * (data 2).val := by
  constructor
  · rintro ⟨n, bytes, _, _, span⟩
    rw [varBytes] at bytes
    split at bytes
    · omega
    · rename_i large
      obtain ⟨low, high⟩ := bytes
      change varBytes data 2 (n / 128) at high
      rw [varBytes] at high
      split at high
      · rename_i small
        rw [groups, if_neg large, groups, if_pos small] at span
        omega
      · omega
  · rintro ⟨nonzero, span⟩
    let n := (data 1).val - 128 + 128 * (data 2).val
    have large : ¬ n < 128 := by omega
    have small : n / 128 < 128 := by omega
    refine ⟨n, ?_, by omega, ?_, ?_⟩
    · rw [varBytes, if_neg large, varBytes, if_pos small]
      change (data 1).val = 128 + n % 128 ∧ (data 2).val = n / 128
      omega
    · rw [groups, if_neg large, groups, if_pos small]
      decide
    · rw [groups, if_neg large, groups, if_pos small]
      omega

theorem truncated (data : Wire) (len : Nat)
    (short : len < 2 ∨ (128 ≤ (data 1).val ∧ len < 3)) : ¬ framed data len := by
  rintro ⟨n, bytes, _, _, span⟩
  rw [varBytes] at bytes
  rw [groups] at span
  split at bytes <;> split at span <;> omega

theorem redundant (data : Wire) (len : Nat)
    (lo : 128 ≤ (data 1).val) (zero : (data 2).val = 0) : ¬ framed data len := by
  rw [two data len lo (by omega)]
  omega

theorem equivalent (data : Wire) (len : Nat) : direct data len ↔ norito data len := by
  unfold direct norito
  split
  · have := truncated data len (by omega)
    simp [this] <;> omega
  split
  · omega
  split
  · rename_i other
    simp [other] <;> omega
  have tag : (data 0).val = 1 := by omega
  split
  · have := truncated data len (by omega)
    simp [this] <;> omega
  split
  · rename_i small
    rw [one data len small]
    omega
  rename_i large
  have lo : 128 ≤ (data 1).val := by omega
  split
  · rename_i bad
    rcases bad with short | zero
    · have := truncated data len (by omega)
      simp [this] <;> omega
    · have := redundant data len lo zero
      simp [this] <;> omega
  split
  · rename_i hi
    rw [two data len lo hi]
    omega
  · simp [tag]

end BlockOption
