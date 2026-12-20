import LocalCSecondCommitFind
import LocalCSecondDispatch

/-!
Read the two payload owners from the actual descriptors stored in
the new bucket and compare them with the caller's owner record. The
live storage ID is just beyond the two possible input IDs.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory Byte window Cell)
open LocalCPrepare (count used block)
open LocalCAppend (parent)
open LocalCReuse (Plan Object LiveSlot)
open LocalCRecord (owner find)
open LocalCCandidate (metadata)
open LocalCInput (Write descriptor)
open LocalCDecision (data)
open LocalCSecond (pair)
open LocalCTest (word)

attribute [local irreducible] LocalCImages.scalar data

structure Ownership (v : Visible) (z : Memory) (base a b : Nat) (k val : List Byte) : Prop where
  storage : (find 8208 0 3).val v z = some (block (count k val))
  storageID : word v z (parent k) 8 = word v z (block (count k val)+16) 8
  key : (owner (metadata z 8208)).val v z = word v z (parent k+24) 8
  value : (owner (metadata z 8232)).val v z = word v z (parent k+32) 8
  keyBytes : data z 8208 = k
  valBytes : data z 8232 = val
  inventory : ∀ i ptr n id, LiveSlot v z i ptr n id ↔
    Slot a b k val i ptr n ∧ id = base+i+1
  interval : ∀ id, (∃ i ptr n, LiveSlot v z i ptr n id) ↔
    base < id ∧ id ≤ base+count k val+1

variable {v : Visible} {z : Memory} {base a b i s ptr id dst addr : Nat}
  {key val xs : List Byte}

theorem sameDescriptor (obj : Object v z i s ptr id dst xs)
    (bytes : window z ⟨addr,(descriptor ptr xs.length).length⟩ =
      (descriptor ptr xs.length).map Cell.byte) :
    metadata z addr = metadata z dst ∧ data z addr = xs := by
  have small : ptr < 2^64 := by
    by_cases nil : xs = []
    · rw [obj.place.null nil];decide
    have bound := obj.place.range nil
    omega
  have len := obj.limit
  have copied : Write z z addr (descriptor ptr xs.length) := ⟨bytes,fun _ _ => rfl⟩
  have same := (copied.header small (by omega)).2.trans obj.fields.symm
  refine ⟨same,Eq.trans ?_ obj.value⟩
  rw [data,data,same]

theorem ownership (plan : Plan a b key val)
    (h : Settled v z base a b key val (pair a b key val)) :
    Ownership v z base a b key val := by
  have stored := h.bytes
  unfold pair at stored
  obtain ⟨left,right⟩ := LocalCDispatch.separate stored
  rw [LocalCInput.width] at right
  obtain ⟨k,first⟩ := sameDescriptor h.left left
  obtain ⟨b,second⟩ := sameDescriptor h.right right
  obtain ⟨one,two⟩ := h.resolved plan
  refine ⟨h.storage,h.ownerWords.head.trans h.registered.identity.symm,?_,?_,
    first,second,fun _ _ _ _ => h.inventory,fun _ => h.interval⟩
  · rw [k,one,h.keyID]
  · rw [b,two,h.valID]

run_cmd do
  checkNativeProofAxioms ``sameDescriptor
  checkNativeProofAxioms ``ownership

end NativeProof.LocalCSecondGrant
