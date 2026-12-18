import TableABI

/-!
Carry each original line, including LF, as a numeral. The extra high
byte distinguishes trailing zero bytes and the empty list. This keeps
the disposable Lean input small without relying on a digest.
-/
namespace NativeProof.LocalWireBytes

def pack : List Nat → Nat
  | [] => 1
  | x :: xs => x + 256 * pack xs

def unpack (n : Nat) : List Nat :=
  if n < 256 then [] else n % 256 :: unpack (n / 256)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem positive (xs : List Nat) : 0 < pack xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => rw [pack]; omega

theorem recover {xs : List Nat} (ok : ∀ x ∈ xs, x < 256) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rw [pack, unpack, if_pos (by decide)]
  | cons x xs ih =>
    have h := ok x List.mem_cons_self
    have pos := positive xs
    rw [pack, unpack, if_neg (by omega)]
    rw [show (x + 256 * pack xs) % 256 = x by omega,
        show (x + 256 * pack xs) / 256 = pack xs by omega,
        ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))]

def digit (n : Nat) := if n < 10 then 48 + n else 87 + n

def pair (b : UInt8) : List Nat := [digit (b.toNat / 16), digit (b.toNat % 16)]

def hex (xs : TableABI.Raw) : List Nat :=
  if xs.isEmpty then [45] else xs.flatMap pair

def value (d : Nat) : Option Nat :=
  if 48 ≤ d ∧ d ≤ 57 then some (d - 48)
  else if 97 ≤ d ∧ d ≤ 102 then some (d - 87)
  else none

def fromPairs : List Nat → Option TableABI.Raw
  | [] => some []
  | a :: b :: tail => do
    let x ← value a
    let y ← value b
    return UInt8.ofNat (16 * x + y) :: (← fromPairs tail)
  | [_] => none

def unhex (xs : List Nat) : Option TableABI.Raw :=
  if xs = [45] then some []
  else if xs.isEmpty then none
  else fromPairs xs

private theorem inverse {n : Nat} (lt : n < 16) : value (digit n) = some n := by
  by_cases h : n < 10
  · rw [digit, if_pos h, value, if_pos (by omega)]
    congr 1
    omega
  · rw [digit, if_neg h, value, if_neg (by omega), if_pos (by omega)]
    congr 1
    omega

private theorem pairs (xs : TableABI.Raw) : fromPairs (xs.flatMap pair) = some xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have h := b.toBitVec.isLt
    change b.toNat < 256 at h
    simp only [List.flatMap_cons, pair, List.cons_append, List.nil_append, fromPairs,
      inverse (show b.toNat / 16 < 16 by omega), inverse (show b.toNat % 16 < 16 by omega),
      ih]
    change some (UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) :: xs) = _
    rw [Nat.div_add_mod, UInt8.ofNat_toNat]

theorem images (xs : TableABI.Raw) : unhex (hex xs) = some xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change unhex ((x :: xs).flatMap pair) = _
    rw [unhex, if_neg (by simp [pair]), if_neg (by simp [pair])]
    exact pairs _

theorem descriptor (x : Nat) (fits : x < 2^192) :
    (unhex (hex (TableABI.word 24 x))).map TableABI.little = some x := by
  rw [images, Option.map_some, TableABI.roundtrip 24 x fits]

theorem controls :
    unhex [] = none ∧ unhex [45] = some [] ∧ unhex [48,65] = none ∧
    unhex [48,97] = some [10] ∧ unhex [48] = none ∧ pack [65,10] ≠ pack [65,13,10] ∧
    pack [65,10] ≠ pack [65,10,0] := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``images
  checkNativeProofAxioms ``descriptor
  checkNativeProofAxioms ``controls

end NativeProof.LocalWireBytes
