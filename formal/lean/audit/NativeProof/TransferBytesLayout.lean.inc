import TransferBytes
import EraseBytes
import ReplaceBytes

/-!
Relate a write or snapshot copy at a physical address to an existing
bucket projection. The hypotheses describe the entire original block,
including its spare bytes. The source may be the same block on removal.
-/
namespace NativeProof.TransferBytesLayout
open TableABI (Raw)
open TransferBytes (Memory Known Outside move place bytes write)

variable {h after : Memory} {p q dst src n : Nat} {left right data : Raw}

theorem split (h : Memory) (p : Nat) (left right : Raw) :
    Known h p (left ++ right) ↔ Known h p left ∧ Known h (p + left.length) right := by
  constructor
  · intro both
    constructor
    · intro i hi
      rw [both i (by rw [List.length_append]; omega), List.getElem?_append_left hi]
    · intro i hi
      rw [Nat.add_assoc, both (left.length+i) (by rw [List.length_append]; omega),
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  · rintro ⟨first, second⟩ i hi
    by_cases old : i < left.length
    · rw [first i old, List.getElem?_append_left old]
    · rw [List.length_append] at hi
      rw [List.getElem?_append_right (by omega)]
      have hit := second (i-left.length) (by omega)
      rw [show p + left.length + (i-left.length) = p+i by omega] at hit
      exact hit

theorem slice (before : Known h p data) (offset n : Nat) (limit : offset ≤ data.length) :
    Known h (p+offset) ((data.drop offset).take n) := by
  have all : Known h p (data.take offset ++ data.drop offset) := by
    rw [List.take_append_drop]
    exact before
  have rest := ((split _ _ _ _).mp all).2
  rw [List.length_take, Nat.min_eq_left limit] at rest
  apply ((split _ _ _ ((data.drop offset).drop n)).mp _).1
  rw [List.take_append_drop]
  exact rest

theorem keep (before : Known h p data) (frame : Outside h after dst n)
    (apart : p + data.length ≤ dst ∨ dst + n ≤ p) : Known after p data := by
  intro i hi
  rw [frame _ (by omega), before i hi]

-- A physical update within an allocation appears at the same offset
-- of its byte list. Bytes before and after the update remain in place.
theorem overwrite (before : Known h p data) (offset : Nat) (incoming : Raw)
    (fits : offset + incoming.length ≤ data.length) :
    Known (place h (p+offset) incoming) p
      (data.take offset ++ incoming ++ data.drop (offset+incoming.length)) := by
  have front := ((split h p (data.take offset) (data.drop offset)).mp
    (by rw [List.take_append_drop]; exact before)).1
  have tail := ((split h p (data.take (offset+incoming.length))
    (data.drop (offset+incoming.length))).mp (by rw [List.take_append_drop]; exact before)).2
  have len : (data.take offset).length = offset := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  rw [List.length_take, Nat.min_eq_left fits, ← Nat.add_assoc] at tail
  obtain ⟨installed, frame⟩ := TransferBytes.installed h (p+offset) incoming
  rw [split, split, List.length_append, len, ← Nat.add_assoc]
  exact ⟨⟨keep front frame (by omega), installed⟩, keep tail frame (by omega)⟩

theorem copy (fromBytes : Known h q right) (toBytes : Known h p left)
    (source destination n : Nat) (sourceFits : source + n ≤ right.length)
    (destFits : destination + n ≤ left.length) :
    Known (move h (p+destination) (q+source) n) p
      (left.take destination ++ (right.drop source).take n ++ left.drop (destination+n)) := by
  have captured := slice fromBytes source n (by omega)
  have len : ((right.drop source).take n).length = n := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have installed := overwrite toBytes destination ((right.drop source).take n) (by omega)
  rw [TransferBytes.snapshot captured len.symm]
  rw [len] at installed
  exact installed

-- This is the original C removal window in bytes. The bounds admit
-- all overlapping shifts and a zero-size move from the endpoint.
theorem erase (before : Known h p data) (w : EraseMove.Window)
    (sourceFits : w.src * 48 + w.bytes ≤ data.length)
    (destFits : w.dst * 48 + w.bytes ≤ data.length) :
    Known (move h (p+w.dst*48) (p+w.src*48) w.bytes) p (EraseBytes.move data w) :=
  copy before before _ _ _ sourceFits destFits

-- The value setter saves the original 24-byte field and writes a
-- replacement in its place. The original key remains in the prefix.
theorem replace {old : Raw} (before : Known h p (left ++ old ++ right))
    (width : old.length = 24) (x : Nat) :
    ReplaceBytes.exchange (left ++ old ++ right) (bytes [x]) left.length =
      some (left ++ bytes [x] ++ right, old) ∧
    Known h (p+left.length) old ∧
    Known (write h (p+left.length) [x]) p (left ++ bytes [x] ++ right) := by
  have saved := ((split _ _ _ _).mp ((split _ _ _ _).mp before).1).2
  refine ⟨ReplaceBytes.field _ _ _ _ width, saved, ?_⟩
  have incoming : (bytes [x]).length = 24 := TransferBytes.size [x]
  have result := overwrite before left.length (bytes [x]) (by
    rw [List.length_append, List.length_append, width, incoming]
    omega)
  have pos : (left ++ old).length = left.length + (bytes [x]).length := by
    rw [List.length_append, width, incoming]
  rw [List.drop_left' pos, List.append_assoc left old, List.take_left] at result
  exact result

-- GrowHeap.replay supplies the new allocation before appending.
-- An append writes a key and value, including their full length words.
theorem append {heap next : GrowHeap.Heap} {r : GrowC.Receipt}
    (b : ByteReserve.Block) (name index x y : Nat)
    (prepared : GrowHeap.replay heap r.events = some next)
    (success : r.ok = true) (dest : r.ptr = some name)
    (allocated : next name = some data) (before : Known h p data)
    (fits : index*48+48 ≤ data.length) :
    ∃ block : ByteReserve.Block,
      BucketHeap.write (bytes [x,y]) heap b index r =
        some (GrowHeap.put next name (some block.bytes), block) ∧
      Known (write h (p+index*48) [x,y]) p block.bytes := by
  let changed := data.take (index*48) ++ bytes [x,y] ++ data.drop (index*48+48)
  refine ⟨⟨some name, index*48+48, changed⟩, ?_, ?_⟩
  · simp only [BucketHeap.write, prepared, success, dest, allocated, Option.bind_eq_bind,
      Option.bind_some, Bool.not_true, Bool.false_eq_true, if_false, if_pos fits]
    rfl
  · have incoming : (bytes [x,y]).length = 48 := TransferBytes.size [x,y]
    have result := overwrite before (index*48) (bytes [x,y]) (by rw [incoming]; exact fits)
    rw [incoming] at result
    exact result

-- Growth copies the old allocation into disjoint fresh storage. The
-- projected release is a separate, subsequent event.
theorem growth {heap : GrowHeap.Heap} {old fresh : Nat}
    (source : heap old = some right) (destination : heap fresh = some left)
    (different : old ≠ fresh) (fromBytes : Known h q right) (toBytes : Known h p left)
    (apart : q + right.length ≤ p ∨ p + left.length ≤ q)
    (sourceFits : n ≤ right.length) (destFits : n ≤ left.length) :
    GrowHeap.applyEvent heap (.copy old fresh n) =
      some (GrowHeap.put heap fresh (some (right.take n ++ left.drop n))) ∧
    Known (move h p q n) p (right.take n ++ left.drop n) ∧
    Known (move h p q n) q right := by
  have copied := copy fromBytes toBytes 0 0 n (by omega) (by omega)
  refine ⟨?_, by simpa using copied, keep fromBytes (TransferBytes.frame h p q n) (by omega)⟩
  simp [GrowHeap.applyEvent, source, destination, different, sourceFits, destFits]

run_cmd do
  checkNativeProofAxioms ``split
  checkNativeProofAxioms ``slice
  checkNativeProofAxioms ``keep
  checkNativeProofAxioms ``overwrite
  checkNativeProofAxioms ``copy
  checkNativeProofAxioms ``erase
  checkNativeProofAxioms ``replace
  checkNativeProofAxioms ``append
  checkNativeProofAxioms ``growth

end NativeProof.TransferBytesLayout
