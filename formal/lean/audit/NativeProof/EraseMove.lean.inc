import SelectedCore

/-!
The generated C remove intrinsic at entry granularity. The model assumes
a live, exclusively borrowed array, the reviewed C layout and memmove's
snapshot specification. Unused storage after the length update is not a
live chain entry. Pointer provenance and object bytes are outside the model.
-/
namespace NativeProof.EraseMove
open SearchRead (Chain)
open SelectedCore (Entry)
open ByteReserve (Word limit)
open WideReserve (slots)

inductive Guard where
  | ge
  | gt

inductive Index where
  | zero
  | atIndex
  | next

structure Program where
  guard : Guard
  saved : Index
  dst : Index
  src : Index
  skipped : Nat
  stride : Nat
  decrement : Nat

def program : Program := @program@

private def word (n : Nat) := BitVec.ofNat 64 n

-- Compare unsigned magnitudes. At the entry budget, an index too
-- large to encode in a machine word is always out of range.
def Guard.reject (g : Guard) (i n : Nat) : Bool :=
  match g with
  | .ge => decide (i ≥ n)
  | .gt => decide (i > n)

theorem guardWord (i n : Word) :
    program.guard.reject i.toNat n.toNat = decide (i ≥ n) := by
  change decide (n.toNat ≤ i.toNat) = decide (n ≤ i)
  simp only [BitVec.le_def]

def Index.resolve (idx : Index) (i : Nat) : Nat :=
  match idx with
  | .zero => 0
  | .atIndex => i
  | .next => (word i + 1).toNat

structure Window where
  dst : Nat
  src : Nat
  bytes : Nat
  live : Nat

def window (p : Program) (n i : Nat) : Window :=
  ⟨p.dst.resolve i, p.src.resolve i,
    ((word n - word i - word p.skipped) * word p.stride).toNat,
    (word n - word p.decrement).toNat⟩

-- Source and destination may overlap. Take a snapshot of the source
-- before replacing any entries. Keep the old physical tail for now.
def overwrite (xs : Chain) (dst src count : Nat) : Chain :=
  let snapshot := (xs.drop src).take count
  xs.take dst ++ snapshot ++ xs.drop (dst + count)

def memmove (xs : Chain) (w : Window) : Option Chain :=
  if w.bytes % 48 = 0 ∧ w.dst * 48 + w.bytes ≤ xs.length * 48 ∧
      w.src * 48 + w.bytes ≤ xs.length * 48 then
    some (overwrite xs w.dst w.src (w.bytes / 48))
  else none

inductive Outcome where
  | fault
  | invalid
  | returned (xs : Chain) (old : Entry)
  deriving DecidableEq

-- Distinguish a guard fault from an invalid read, a move that splits
-- an entry or exceeds the array, or an impossible new logical length.
def run (p : Program) (xs : Chain) (i : Nat) : Outcome :=
  if p.guard.reject i xs.length then .fault
  else
    match xs[p.saved.resolve i]? with
    | none => .invalid
    | some e =>
      let w := window p xs.length i
      match memmove xs w with
      | none => .invalid
      | some ys =>
        if w.live ≤ ys.length then .returned (ys.take w.live) e else .invalid

def start (xs : Chain) (i : Nat) : Option (Chain × Entry) :=
  match run program xs i with
  | .returned ys e => some (ys, e)
  | _ => none

private theorem natWord {n : Nat} (small : n < 2 ^ 64) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

-- Compute in 64-bit words first. The length bound excludes wrapping in
-- the source index, either subtraction, and the byte multiplication.
theorem exactWindow (n i : Nat) (bound : n ≤ slots 48) (valid : i < n) :
    window program n i = ⟨i, i + 1, (n - i - 1) * 48, n - 1⟩ := by
  rw [WideReserve.entryLimit.1] at bound
  have len : (word n).toNat = n := natWord (by omega)
  have idx : (word i).toNat = i := natWord (by omega)
  have one : (word 1).toNat = 1 := by decide
  have diff : (word n - word i).toNat = n - i := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, len, idx]; omega), len, idx]
  have rest : (word n - word i - word 1).toNat = n - i - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, diff, one]; omega), diff, one]
  have live : (word n - word 1).toNat = n - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, len, one]; omega), len, one]
  have src : (word i + 1).toNat = i + 1 := by
    rw [BitVec.toNat_add, idx, show (1 : Word).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
  have count : ((word n - word i - word 1) * word 48).toNat = (n - i - 1) * 48 := by
    rw [BitVec.toNat_mul, rest, show (word 48).toNat = 48 by decide, Nat.mod_eq_of_lt (by omega)]
  simp only [window, program, Index.resolve, src, live, count]

/-- Both byte intervals end exactly where they should, and fit within
the occupied part of the allocation, including a one-past source. -/
theorem bounds (n i : Nat) (bound : n ≤ slots 48) (valid : i < n) :
    let w := window program n i
    w.dst * 48 + w.bytes = (n - 1) * 48 ∧
    w.src * 48 + w.bytes = n * 48 ∧
    n * 48 ≤ limit ∧ limit < 2 ^ 64 ∧
    (w.bytes = 0 ↔ i + 1 = n) := by
  rw [exactWindow _ _ bound valid]
  have size : n * 48 ≤ limit := Nat.mul_le_of_le_div _ _ _ bound
  dsimp only
  exact ⟨by omega, by omega, size, by decide, by omega⟩

-- Zero bytes at the one-past source leave the entire underlying array
-- unchanged. Only the subsequent length assignment hides the old tail.
theorem last (xs : Chain) (i : Nat) (bound : xs.length ≤ slots 48)
    (final : i + 1 = xs.length) :
    let w := window program xs.length i
    w.src = xs.length ∧ w.bytes = 0 ∧ memmove xs w = some xs := by
  rw [exactWindow _ _ bound (by omega)]
  have zero : xs.length - i - 1 = 0 := by omega
  simp [zero, final, memmove, overwrite, show i ≤ xs.length by omega]

-- Before shrinkage the old last slot remains in memory, even if its
-- value has already been shifted one slot to the left.
theorem moved (xs : Chain) (i : Nat) (bound : xs.length ≤ slots 48) (valid : i < xs.length) :
    memmove xs (window program xs.length i) =
      some (xs.eraseIdx i ++ xs.drop (xs.length - 1)) := by
  rw [exactWindow _ _ bound valid, memmove]
  dsimp only
  rw [if_pos ⟨Nat.mul_mod_left .., by omega, by omega⟩, Nat.mul_div_cancel _ (by decide)]
  have enough : (xs.drop (i + 1)).length ≤ xs.length - i - 1 := by
    rw [List.length_drop]
    omega
  rw [overwrite, List.eraseIdx_eq_take_drop_succ]
  rw [List.take_of_length_le enough, show i + (xs.length - i - 1) = xs.length - 1 by omega]

theorem unchangedExtent (xs : Chain) (i : Nat) (bound : xs.length ≤ slots 48)
    (valid : i < xs.length) :
    (memmove xs (window program xs.length i)).map List.length = some xs.length := by
  rw [moved _ _ bound valid, Option.map_some, List.length_append,
    List.length_eraseIdx_of_lt valid, List.length_drop]
  congr 1
  omega

theorem returned (xs : Chain) (i : Nat) (bound : xs.length ≤ slots 48) (valid : i < xs.length) :
    run program xs i = .returned (xs.eraseIdx i) xs[i] := by
  have go : program.guard.reject i xs.length = false :=
    decide_eq_false (Nat.not_le.mpr valid)
  have saved : xs[program.saved.resolve i]? = some xs[i] := by
    change xs[i]? = _
    exact List.getElem?_eq_getElem valid
  simp only [run, go, Bool.false_eq_true, if_false, saved, moved _ _ bound valid]
  rw [exactWindow _ _ bound valid]
  dsimp only
  have len := List.length_eraseIdx_of_lt valid
  rw [if_pos (by rw [List.length_append, len]; omega), List.take_left' len]

theorem fault (xs : Chain) (i : Nat) (past : xs.length ≤ i) :
    run program xs i = .fault := by
  have stop : program.guard.reject i xs.length = true := decide_eq_true past
  simp [run, stop]

/-- Matching result and saved pair for every chain under the entry
budget. Invalid input traps before reading a slot. -/
theorem control (xs : Chain) (i : Nat) (bound : xs.length ≤ slots 48) :
    start xs i = SelectedCore.erase xs i := by
  rw [start, SelectedCore.erase_eq]
  by_cases valid : i < xs.length
  · rw [returned _ _ bound valid, List.getElem?_eq_getElem valid]
    rfl
  · have past := Nat.le_of_not_gt valid
    rw [fault _ _ past, List.getElem?_eq_none past]
    rfl

-- Every bucket in a history table satisfying the existing representation
-- invariant already has the budget needed by control.
theorem bucket (t : HistoryTable.TableState) (good : HistoryTable.Sound t)
    (b : Fin 4) (i : Nat) :
    start (t.buckets b) i = SelectedCore.erase (t.buckets b) i :=
  control _ _ (Nat.le_trans (good.room b) (good.budget b))

-- Change the generated C operands before projecting these controls.
-- The first move below overlaps. The last input does not move a byte.
@edits@

private def a : Entry := ([1], [10])
private def b : Entry := ([5], [20])
private def c : Entry := ([9], [30])
private def d : Entry := ([13], [40])

theorem examples :
    run program [a, b, c, d] 1 = .returned [a, c, d] b ∧
    run program [a, b, c, d] 4 = .fault ∧
    run program [a, b, c] 1 = .returned [a, c] b ∧
    run program [a, b, c] 2 = .returned [a, b] c := by decide +kernel

theorem changed :
    run lateGuard [a, b, c, d] 4 = .invalid ∧
    run saveFirst [a, b, c, d] 1 = .returned [a, c, d] a ∧
    run lateDest [a, b, c, d] 1 = .returned [a, b, c] b ∧
    run sameSource [a, b, c, d] 1 = .returned [a, b, c] b ∧
    run shortMove [a, b, c, d] 1 = .returned [a, c, c] b ∧
    run longMove [a, b, c, d] 1 = .invalid ∧
    run wrongStride [a, b, c] 1 = .invalid ∧
    run staleLength [a, b, c, d] 1 = .returned [a, c, d, d] b := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``guardWord
  checkNativeProofAxioms ``exactWindow
  checkNativeProofAxioms ``bounds
  checkNativeProofAxioms ``last
  checkNativeProofAxioms ``moved
  checkNativeProofAxioms ``unchangedExtent
  checkNativeProofAxioms ``returned
  checkNativeProofAxioms ``fault
  checkNativeProofAxioms ``control
  checkNativeProofAxioms ``bucket
  checkNativeProofAxioms ``examples
  checkNativeProofAxioms ``changed

end NativeProof.EraseMove
