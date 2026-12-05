import Makoto.Crc64Fold
import Makoto.NativeLoops
import Lean

/-! Two eight-lane snapshot copies in the ARM64 CRC64 loop. Each copied
byte and each checksum operand come from the same immutable 128-byte local.
The C dispatcher supplies disjoint source and destination ranges. -/
namespace Makoto.Crc64Copy
open Makoto.Crc64
open Makoto.Crc64Fold
open Makoto.NativeLoops.Suffix (move)

abbrev Byte := BitVec 8
abbrev Memory := Nat → Byte
abbrev Snapshot := Fin 128 → Byte

def load (m : Memory) (s : Nat) : Snapshot := fun j => m (s+j.val)

def store (m : Memory) (d : Nat) (bytes : Snapshot) : Memory := fun p =>
  if h : d ≤ p ∧ p < d + 128 then bytes ⟨p-d, by omega⟩ else m p

def lane (bytes : Snapshot) (i : Fin 8) : Wide :=
  let le := List.ofFn fun j : Fin 16 => bytes ⟨16*i.val+j.val, by omega⟩
  le.foldr (fun b w => (w <<< (8 : Nat)) ||| b.setWidth 128) 0

def foldLane (kl kh : Word) (old input : Wide) : Wide :=
  fold (lo old) (hi old) kl kh ^^^ input

/-- The pointer-distance guard selects disjoint half-open ranges. Buffer
validity and representability of the native addresses are caller obligations. -/
theorem disjoint_guard (s d n : Nat) :
    (if d ≥ s then d-s else s-d) ≥ n ↔ s+n ≤ d ∨ d+n ≤ s := by
  split <;> omega

/-- Relocating a deferred suffix checks its source against the entire new
destination. Its final subrange inherits that separation. -/
theorem relocated_guard (s d pre len : Nat)
    (fits : pre ≤ len)
    (separate : ¬ (if s < d then d-s < len-pre else s-d < len)) :
    s+(len-pre) ≤ d+pre ∨ (d+pre)+(len-pre) ≤ s := by
  split at separate <;> omega

/-- Advancing both pointers to any 256-byte window keeps the ranges disjoint. -/
theorem stride_window (s d n off : Nat) (separate : s+n ≤ d ∨ d+n ≤ s)
    (fits : off+256 ≤ n) : (s+off)+256 ≤ d+off ∨ (d+off)+256 ≤ s+off := by omega

/-- Taking one snapshot and storing it copies every byte, preserving the rest
of memory, even when source and destination coincide within that one group. -/
theorem store_load (m : Memory) (s d : Nat) : store m d (load m s) = move m s d 128 := by
  funext p
  simp only [store, load, move]
  split <;> rfl

/-- With the two disjoint 256-byte ranges required by the caller, the first
store preserves every byte read by the second group. -/
theorem second_load (m : Memory) (s d : Nat) (disjoint : s + 256 ≤ d ∨ d + 256 ≤ s) :
    load (store m d (load m s)) (s+128) = load m (s+128) := by
  funext j
  have bound := j.isLt
  simp only [load, store]
  rw [dif_neg (by omega)]

/-- Both stores together have the same effect at every memory address as
copying the 256 original bytes. -/
theorem two_stores (m : Memory) (s d : Nat) (disjoint : s + 256 ≤ d ∨ d + 256 ≤ s) :
    let first := store m d (load m s)
    store first (d+128) (load first (s+128)) = move m s d 256 := by
  dsimp only
  rw [second_load _ _ _ disjoint, store_load]
  funext p
  simp only [store, load, move]
  by_cases left : d ≤ p ∧ p < d+128
  · simp only [if_pos left, dif_neg (show ¬(d+128 ≤ p ∧ p < d+128+128) by omega),
      if_pos (show d ≤ p ∧ p < d+256 by omega)]
  · by_cases right : d+128 ≤ p ∧ p < d+128+128
    · simp only [dif_pos right, if_pos (show d ≤ p ∧ p < d+256 by omega)]
      apply congrArg m
      omega
    · rw [dif_neg right, if_neg left, if_neg (by omega)]

/-- Whether the call stores the snapshot or only reads it, each lane folds
its own original word with the certified stride. -/
theorem group_remainders {stride : Nat} {kl kh : Word}
    (used : (stride, kl, kh) ∈ hardwarePairs) (previous : Fin 8 → Wide)
    (bytes : Snapshot) (i : Fin 8) :
    let input := lane bytes i
    let result := foldLane kl kh (previous i) input
    laneRemainder (lo result) (hi result) =
      advance (128*stride) (laneRemainder (lo (previous i)) (hi (previous i))) ^^^
      laneRemainder (lo input) (hi input) :=
  fold_load_correct used _ _ _

/-- The 16 lanes advanced by the two helper calls consume their own original
wire blocks, including the eight loaded after the first destination store. -/
theorem stride16_remainders {kl kh : Word} (used : (16,kl,kh) ∈ hardwarePairs)
    (m : Memory) (s d : Nat) (disjoint : s + 256 ≤ d ∨ d + 256 ≤ s)
    (low high : Fin 8 → Wide) (i : Fin 8) :
    let first := load m s
    let second := load (store m d first) (s+128)
    let residue := fun x : Wide => laneRemainder (lo x) (hi x)
    residue (foldLane kl kh (low i) (lane first i)) =
      advance 2048 (residue (low i)) ^^^ residue (lane (load m s) i) ∧
    residue (foldLane kl kh (high i) (lane second i)) =
      advance 2048 (residue (high i)) ^^^ residue (lane (load m (s+128)) i) := by
  dsimp only
  rw [second_load _ _ _ disjoint]
  exact ⟨group_remainders used _ _ _, group_remainders used _ _ _⟩

open Lean in
run_cmd do
  for name in [``disjoint_guard, ``relocated_guard, ``stride_window, ``two_stores, ``stride16_remainders] do
    for dep in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on disallowed dependency {dep}"

end Makoto.Crc64Copy
