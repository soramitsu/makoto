import BucketLayout
import EraseMove

/-!
Apply the C removal window to a single byte allocation. The source and
destination can overlap. The source bytes and saved descriptor are both
read before writing the destination. Bytes left behind by shortening a
bucket represent the old last entry but confer no additional ownership.
-/
namespace NativeProof.EraseBytes
open BucketHeap BucketLayout
open ByteReserve (Block)
open GrowHeap (Heap put)
open SearchRead (Chain)
open EraseMove (program window)

def move (raw : List UInt8) (w : EraseMove.Window) : List UInt8 :=
  let snapshot := (raw.drop (w.src * 48)).take w.bytes
  raw.take (w.dst * 48) ++ snapshot ++ raw.drop (w.dst * 48 + w.bytes)

def run (h : Heap) (b : Block) (i : Nat) : Option (Heap × Block × List UInt8) := do
  let n := b.len / 48
  if program.guard.reject i n then failure else
    let q ← b.ptr
    let raw ← h q
    let start := program.saved.resolve i * 48
    let w := window program n i
    if start + 48 ≤ raw.length ∧ w.src * 48 + w.bytes ≤ raw.length ∧
        w.dst * 48 + w.bytes ≤ raw.length then
      let saved := (raw.drop start).take 48
      let data := move raw w
      return (put h q (some data), ⟨some q, w.live * 48, data⟩, saved)
    else failure

variable {fits : Layout} {h : Heap} {b : Block} {xs : Chain} {cap : Nat}

private theorem count (before : Holds fits h b xs cap) : b.len / 48 = xs.length := by
  rw [before.used, Nat.mul_div_cancel _ (by decide)]

theorem fault (before : Holds fits h b xs cap) (i : Nat) (past : xs.length ≤ i) :
    EraseMove.start xs i = none ∧ run h b i = none := by
  have stop : program.guard.reject i xs.length = true := decide_eq_true past
  simp [run, count before, stop, EraseMove.start, EraseMove.fault _ _ past]
  rfl

private theorem slices (raw left part right spare : List UInt8) (i n : Nat)
    (data : raw = left ++ part ++ right ++ spare)
    (pre : left.length = i * 48) (width : part.length = 48)
    (tail : right.length = (n - i - 1) * 48) :
    raw.take (i * 48) = left ∧
    (raw.drop (i * 48)).take 48 = part ∧
    (raw.drop ((i + 1) * 48)).take ((n - i - 1) * 48) = right := by
  have atNext : (left ++ part).length = (i + 1) * 48 := by
    rw [List.length_append, pre, width]
    omega
  rw [data, List.append_assoc (left ++ part)]
  have last := List.drop_left' (l₂ := right ++ spare) atNext
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' pre]
  · rw [List.append_assoc, List.drop_left' pre, List.take_left' width]
  · rw [last, List.take_left' tail]

private theorem saved (before : Holds fits h b xs cap) (i : Nat) (hit : i < xs.length) :
    fits xs[i] ((b.bytes.drop (i * 48)).take 48) := by
  obtain ⟨l, p, r, s, eq, pre, size, tail, _, encoded, _⟩ := split_at before i hit
  rw [(slices _ _ _ _ _ _ _ eq pre size tail).2.1]
  exact encoded

private theorem shifted (before : Holds fits h b xs cap) (i : Nat) (hit : i < xs.length) :
    let data := move b.bytes (window program xs.length i)
    let stop := (xs.eraseIdx i).length * 48
    data.length = b.bytes.length ∧
    Encoding fits (xs.eraseIdx i) (data.take stop) ∧
    data.drop stop = b.bytes.drop stop ∧
    data.take stop = b.bytes.take (i * 48) ++
      (b.bytes.drop ((i + 1) * 48)).take ((xs.length - i - 1) * 48) := by
  obtain ⟨l, p, r, s, eq, pre, size, tail, a, _, c⟩ := split_at before i hit
  obtain ⟨left, _, right⟩ := slices _ _ _ _ _ _ _ eq pre size tail
  have endPos : i * 48 + (xs.length - i - 1) * 48 = (xs.length - 1) * 48 := by omega
  have len : (l ++ r).length = (xs.length - 1) * 48 := by
    rw [List.length_append, pre, tail, endPos]
  have enough := before.valid.1
  rw [before.used] at enough
  rw [EraseMove.exactWindow _ _ (bound before) hit, List.length_eraseIdx_of_lt hit]
  dsimp only [move]
  rw [left, right, endPos]
  refine ⟨?_, ?_, ?_, List.take_left' len⟩
  · rw [List.length_append, len, List.length_drop]
    omega
  · rw [List.take_left' len, List.eraseIdx_eq_take_drop_succ]
    exact join a c
  · rw [List.drop_left' len]

private theorem executed (before : Holds fits h b xs cap) (i : Nat) (hit : i < xs.length)
    (q : Nat) (ptr : b.ptr = some q) (src : h q = some b.bytes) :
    let data := move b.bytes (window program xs.length i)
    run h b i = some (put h q (some data), ⟨some q, (xs.eraseIdx i).length * 48, data⟩,
      (b.bytes.drop (i * 48)).take 48) := by
  have go : program.guard.reject i xs.length = false := decide_eq_false (Nat.not_le.mpr hit)
  have enough := before.valid.1
  rw [before.used] at enough
  have room : i * 48 + 48 ≤ b.bytes.length ∧
      (i + 1) * 48 + (xs.length - i - 1) * 48 ≤ b.bytes.length ∧
      i * 48 + (xs.length - i - 1) * 48 ≤ b.bytes.length := by omega
  simp only [run, count before, go, Bool.false_eq_true, if_false, ptr, src, Option.bind_eq_bind,
    Option.bind_some, show program.saved.resolve i = i from rfl, EraseMove.exactWindow _ _ (bound before) hit,
    if_pos room, List.length_eraseIdx_of_lt hit]
  rfl

theorem erase (before : Holds fits h b xs cap) (i : Nat) (hit : i < xs.length) :
    EraseMove.start xs i = some (xs.eraseIdx i, xs[i]) ∧
    ∃ after last part, run h b i = some (after, last, part) ∧
      Holds fits after last (xs.eraseIdx i) cap ∧ last.ptr = b.ptr ∧
      part = (b.bytes.drop (i * 48)).take 48 ∧ part.length = 48 ∧ fits xs[i] part ∧
      last.len + 48 = b.len ∧ last.bytes.drop last.len = b.bytes.drop last.len ∧
      fits (xs[xs.length - 1]'(by omega)) ((last.bytes.drop last.len).take 48) ∧
      last.bytes.take last.len = b.bytes.take (i * 48) ++
        (b.bytes.drop ((i + 1) * 48)).take ((xs.length - i - 1) * 48) ∧
      ∀ j, b.ptr ≠ some j → after j = h j := by
  refine ⟨by rw [EraseMove.start, EraseMove.returned _ _ (bound before) hit], ?_⟩
  obtain ⟨q, ptr, src⟩ := address before (by omega)
  obtain ⟨size, layout, same, prefixBytes⟩ := shifted before i hit
  let data := move b.bytes (window program xs.length i)
  let len := (xs.eraseIdx i).length * 48
  refine ⟨put h q (some data), ⟨some q, len, data⟩, _, executed before i hit q ptr src,
    install before ptr data size layout, ptr.symm, rfl, ?_, saved before i hit, ?_, same, ?_, prefixBytes, ?_⟩
  · have enough := before.valid.1
    rw [before.used] at enough
    rw [List.length_take, List.length_drop]
    omega
  · change (xs.eraseIdx i).length * 48 + 48 = b.len
    rw [before.used, List.length_eraseIdx_of_lt hit]
    omega
  · change fits _ ((data.drop len).take 48)
    rw [show data.drop len = _ from same, List.length_eraseIdx_of_lt hit]
    exact saved before (xs.length - 1) (by omega)
  · intro j other
    have ne : j ≠ q := by intro e; exact other (e.symm ▸ ptr)
    simp [put, ne]

-- Removing the last element touches no storage, including when the
-- source is one past the end of a full allocation.
theorem last (before : Holds fits h b xs cap) (i : Nat) (final : i + 1 = xs.length) :
    run h b i = some (h, { b with len := b.len - 48 }, (b.bytes.drop (i * 48)).take 48) := by
  have hit : i < xs.length := by omega
  obtain ⟨q, ptr, src⟩ := address before (by omega)
  have zero : xs.length - i - 1 = 0 := by omega
  have length : (xs.length - 1) * 48 = b.len - 48 := by rw [before.used]; omega
  have unchanged : put h q (some b.bytes) = h := by
    funext j
    by_cases eq : j = q <;> simp [put, eq, src]
  rw [executed before i hit q ptr src, EraseMove.exactWindow _ _ (bound before) hit]
  simp [move, zero, List.length_eraseIdx_of_lt hit, length, ptr, unchanged]

run_cmd do
  checkNativeProofAxioms ``fault
  checkNativeProofAxioms ``erase
  checkNativeProofAxioms ``last

end NativeProof.EraseBytes
