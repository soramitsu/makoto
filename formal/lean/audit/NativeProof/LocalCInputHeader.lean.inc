import LocalCInputWrite

/-!
The primitive input return is copied into the caller's 24-byte local
without abstracting its contents to a supplied descriptor. Recover the
three size and pointer values from the actual little-endian stores.
-/
namespace NativeProof.LocalCInput
open LocalCFrame (Memory Visible Byte Cell window value)
open LocalCEvaluation (Policy)
open LocalCMove (Readable Writable Public)
open LocalCHash (encode encodeSize decoded)
open LocalCCandidate (metadata)
open LocalCTest (word)

def descriptor (ptr n : Nat) := encode ptr ++ encode n ++ encode n

variable {v : Visible} {m u : Memory} {dst ptr n a x : Nat} {bs : List Byte}

theorem width (ptr n : Nat) : (descriptor ptr n).length = 24 := by
  simp [descriptor,encodeSize]

theorem Write.field (w : Write m u dst bs) (off : Nat) (bound : off+8 ≤ bs.length) :
    LocalCImages.scalar u (dst+off) 8 = LocalCTest.little ((bs.drop off).take 8) := by
  unfold LocalCImages.scalar
  congr 1
  have sub : (window u ⟨dst+off,8⟩).map value =
      (((window u ⟨dst,bs.length⟩).map value).drop off).take 8 := by
    apply List.ext_getElem
    · simp [window]; omega
    · intro i hi _
      simp [window,Nat.add_assoc]
  rwa [w.bytes] at sub

theorem Write.word (w : Write m u a (encode x)) (pub : Public v a 8)
    (bound : x < 2^64) : word v u a 8 = some x := by
  have live := w.live
  rw [encodeSize] at live
  rw [LocalCAggregate.publicWord pub live]
  have scalar := w.field 0 (by simp [encodeSize])
  have part : (((encode x).drop 0).take 8) = encode x := by simp [List.take_of_length_le,encodeSize]
  rw [part,decoded bound,Nat.add_zero] at scalar
  rw [scalar]

theorem Write.header (w : Write m u dst (descriptor ptr n))
    (addr : ptr < 2^64) (size : n < 2^64) :
    Readable u dst 24 ∧ metadata u dst = ⟨ptr,n,n⟩ := by
  have live := w.live
  rw [width] at live
  have ptrRead := w.field 0 (by rw [width]; decide)
  have lenRead := w.field 8 (by rw [width]; decide)
  have capRead := w.field 16 (by rw [width]; decide)
  have d0 : (((descriptor ptr n).drop 0).take 8) = encode ptr := rfl
  have d8 : (((descriptor ptr n).drop 8).take 8) = encode n := rfl
  have d16 : (((descriptor ptr n).drop 16).take 8) = encode n := rfl
  rw [d0,decoded addr,Nat.add_zero] at ptrRead
  rw [d8,decoded size] at lenRead
  rw [d16,decoded size] at capRead
  exact ⟨live,by rw [metadata,ptrRead,lenRead,capRead]⟩

run_cmd do
  checkNativeProofAxioms ``width
  checkNativeProofAxioms ``Write.field
  checkNativeProofAxioms ``Write.word
  checkNativeProofAxioms ``Write.header

end NativeProof.LocalCInput
