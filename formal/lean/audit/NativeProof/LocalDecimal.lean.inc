import Init.Data.Nat.ToString

/-!
Unsigned decimal fields in the C observer logs. The writer takes successive
remainders. The reader checks the spelling and accumulates from the left.
Neither operation needs the host's integer or text conversion routines.
-/
namespace NativeProof.LocalDecimal

-- Keep computation on byte lists when reducing whole logs in the kernel.
private def digits : Nat → Nat → List Nat
  | 0, n => [48+n]
  | k+1, n => if n < 10 then [48+n] else digits k (n/10) ++ [48+n%10]

def encode (n : Nat) : List Nat := digits n n

private theorem enough (k n : Nat) (le : n ≤ k) :
    digits k n = (Nat.toDigits 10 n).map Char.toNat := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ k ih =>
    rw [digits, Nat.toDigits_eq_if (by decide : 1 < 10)]
    split
    · rename_i h
      simp [Nat.toNat_digitChar_of_lt_ten h]
    · simp [ih (n/10) (by omega), Nat.toNat_digitChar_of_lt_ten (by omega : n%10 < 10)]

theorem ascii (n : Nat) : encode n = n.repr.toList.map Char.toNat := by
  rw [Nat.toList_repr]
  exact enough n n (Nat.le_refl _)

theorem nonempty (n : Nat) : encode n ≠ [] := by
  rw [ascii, Nat.toList_repr, ne_eq, List.map_eq_nil_iff]
  exact Nat.toDigits_ne_nil

theorem digit {n b : Nat} (h : b ∈ encode n) : 48 ≤ b ∧ b ≤ 57 := by
  rw [ascii, Nat.toList_repr, List.mem_map] at h
  obtain ⟨c, mem, rfl⟩ := h
  have ok := Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
  simpa [Char.isDigit] using ok

private theorem single {n : Nat} (small : n < 10) : encode n = [48+n] := by
  simp [ascii, Nat.toList_repr, Nat.toDigits_of_lt_base small, Nat.toNat_digitChar_of_lt_ten small]

private theorem snoc {n d : Nat} (pos : 0 < n) (small : d < 10) :
    encode (10*n+d) = encode n ++ [48+d] := by
  simp [ascii, Nat.toList_repr, ← Nat.toDigits_append_toDigits (by decide) pos small,
    Nat.toDigits_of_lt_base small, Nat.toNat_digitChar_of_lt_ten small]

-- A noninitial digit is legal only after a positive prefix. In particular
-- [48] reads as zero but no longer spelling starting with 48 is accepted.
private def step : Option Nat → Nat → Option Nat
  | none, _ => none
  | some n, b => if 0 < n ∧ 48 ≤ b ∧ b ≤ 57 then some (10*n + (b-48)) else none

private def parse : List Nat → Option Nat
  | [] => none
  | b :: bs => if 48 ≤ b ∧ b ≤ 57 then bs.foldl step (some (b-48)) else none

def decode (xs : List Nat) : Option Nat := do
  let n ← parse xs
  if n < 2^64 then some n else none

private theorem parse_append {xs : List Nat} (ne : xs ≠ []) (b : Nat) :
    parse (xs ++ [b]) = step (parse xs) b := by
  cases xs with
  | nil => contradiction
  | cons c cs =>
    rw [List.cons_append, parse, parse, List.foldl_append]
    split <;> rfl

private theorem parse_encode (n : Nat) : parse (encode n) = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 10
    · rw [single small, parse, if_pos (by omega)]
      simp
    · have pos : 0 < n/10 := by omega
      have eq := snoc pos (by omega : n%10 < 10)
      rw [Nat.div_add_mod] at eq
      rw [eq, parse_append (nonempty _), ih _ (by omega)]
      simp [step, pos, show 48+n%10 ≤ 57 by omega, Nat.div_add_mod]

private theorem failed (xs : List Nat) : xs.foldl step none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem complete (xs : List Nat) {n m : Nat} (ok : xs.foldl step (some n) = some m) :
    encode m = encode n ++ xs := by
  induction xs generalizing n with
  | nil =>
    simp at ok
    simp [ok]
  | cons b bs ih =>
    rw [List.foldl_cons, step] at ok
    split at ok
    · rename_i h
      rw [ih ok, snoc h.1 (by omega : b-48 < 10), List.append_assoc]
      simp [show 48 + (b-48) = b by omega]
    · simp [failed] at ok

private theorem parse_iff {xs : List Nat} {n : Nat} : parse xs = some n ↔ xs = encode n := by
  refine ⟨fun ok => ?_, fun eq => eq ▸ parse_encode n⟩
  cases xs with
  | nil => contradiction
  | cons b bs =>
    rw [parse] at ok
    split at ok
    · rw [complete _ ok, single (by omega : b-48 < 10)]
      simp [show 48 + (b-48) = b by omega]
    · contradiction

theorem decode_iff {xs : List Nat} {n : Nat} :
    decode xs = some n ↔ xs = encode n ∧ n < 2^64 := by
  rw [← parse_iff, decode]
  cases parse xs with
  | none => simp
  | some m => by_cases h : m < 2^64 <;> simp [h] <;> grind

theorem controls :
    decode [48] = some 0 ∧ decode [49,48] = some 10 ∧
    decode [] = none ∧ decode [48,49] = none ∧ decode [43,49] = none ∧
    decode [49,13] = none ∧ decode [58] = none ∧
    decode (encode (2^64-1)) = some (2^64-1) ∧ decode (encode (2^64)) = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``ascii
  checkNativeProofAxioms ``nonempty
  checkNativeProofAxioms ``digit
  checkNativeProofAxioms ``decode_iff
  checkNativeProofAxioms ``controls

end NativeProof.LocalDecimal
