import LocalCSecondCommitIDs
import LocalCAppendOutcome

/-!
Execute the owner's growth and append from the carried bucket ID and
the two incoming words. The owner has exactly one Entry. Recover both
new ID fields from the stored image, without requiring either ID to
equal its index in the current live registry.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory Byte inside window Cell)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Static Run Same Mapped Answer used)
open LocalCReuse (idOf)
open LocalCAppend (parent parentBound)
open LocalCEntry (Words Written chain)
open LocalCCommit (program stamped fieldsInserts appendInserts)
open LocalCHash (encode encodeSize bucket loadInserts)
open LocalCTableInit (Zero)
open LocalCTest (word)
open LocalCInput (Write)

structure Committed (v : Visible) (m t : Memory) (base s : Nat) (key val : List Byte) : Prop where
  words : Words v t (parent key) (s+1) 1
  bytes : window t ⟨parent key+24,16⟩ = (ids base key val).map Cell.byte
  map : Mapped m t
  frame : ∀ j, (j < parent key ∨ parent key+40 ≤ j) → t j = m j
  keyID : word v t (parent key+24) 8 = some (idOf base key)
  valID : word v t (parent key+32) 8 = some (idOf (used base key) val)
  other : ∀ i, i < 4 → i ≠ (bucket key).val → Zero t (chain i) 24

variable {m t : Memory} {v : Visible} {key val : List Byte} {base s a n src dst x : Nat}

theorem Committed.keep (h : Committed v m t base s key val)
    (apart : a+n ≤ 256 ∨ 864 ≤ a) : Same m t a n := by
  have bound := parentBound key
  exact fun _ _ => h.frame _ (by omega)

theorem copiedWord (stat : Static v m) (bound : dst+8 ≤ 8208)
    (source : word v m src 8 = some x) (store : Write t t dst (encode x)) :
    word v t dst 8 = some x := by
  have live := store.live
  rw [encodeSize] at live
  rw [LocalCAggregate.publicWord (stat.pub bound) live]
  have same := (LocalCBucketEnd.initializedWord source).2
  unfold LocalCImages.scalar at same
  rw [LocalCCommit.original source] at same
  have got := store.field 0 (by simp [encodeSize])
  have part : (((encode x).drop 0).take 8) = encode x := by simp [List.take_of_length_le,encodeSize]
  rw [part,same,Nat.add_zero] at got
  rw [got]

theorem ownerResult (stat : Static v m)
    (left : word v m 6992 8 = some (idOf base key))
    (right : word v m 7000 8 = some (idOf (used base key) val))
    (owners : Zero m 256 608)
    (written : Written v m t (parent key) (s+1) (parent key+24) (ids base key val)) :
    Committed v m t base s key val := by
  have bound := parentBound key
  have frame (j : Nat) (h : j < parent key ∨ parent key+40 ≤ j) : t j = m j := by
    apply written.frame <;> simp only [inside,width] <;> omega
  obtain ⟨k,b⟩ := LocalCDispatch.separate
    (xs := encode (idOf base key)) (ys := encode (idOf (used base key) val)) written.bytes
  refine ⟨written.words,by simpa only [width] using written.bytes,written.map,frame,
    copiedWord stat (by omega) left ⟨k,fun _ _ => rfl⟩,
    copiedWord stat (by omega) right ⟨b,fun _ _ => rfl⟩,?_⟩
  intro i idx ne j hj
  have other : Zero m (chain i) 24 :=
    LocalCEntry.zeroPart owners (by unfold chain;omega) (by unfold chain;omega)
  exact (frame _ (by unfold parent chain;omega)).trans (other j hj)

theorem committed (p : Policy) (stat : Static v m) (answer : Answer v m key 0 1 1)
    (flag : word v m 216 8 = some 1) (bucketID : word v m 7040 8 = some (s+1))
    (left : word v m 6992 8 = some (idOf base key))
    (right : word v m 7000 8 = some (idOf (used base key) val))
    (owners : Zero m 256 608) (bound : s ≤ 4) :
    ∃ t, Run v p (program v) m t ∧ Committed v m t base s key val := by
  obtain ⟨lo,hi⟩ := parentBound key
  have ptr : word v m 48 8 = some (parent key) := answer.chain
  obtain ⟨u,first,stamp⟩ := stamped p stat ptr lo (by omega) bucketID (by omega) answer.capacity owners
  obtain ⟨t,last,result⟩ := appended p stat ptr lo hi left right stamp
  refine ⟨t,?_,ownerResult stat left right owners result⟩
  have onGrowth (x : Nat) :
      let q := if x = 0 then LocalCCommit.append v else
        LocalCLookupIO.seq (LocalCCommit.fields v) (LocalCCommit.append v)
      Inserts v q q := by
    dsimp only
    split
    · exact appendInserts v
    · exact LocalCHash.joinInserts (fieldsInserts v) (appendInserts v)
  unfold program
  apply Run.read flag
  · intro x
    split
    · exact .done
    · exact loadInserts onGrowth
  exact Run.read answer.growth onGrowth (first.thenDo last)

run_cmd do
  checkNativeProofAxioms ``Committed.keep
  checkNativeProofAxioms ``copiedWord
  checkNativeProofAxioms ``ownerResult
  checkNativeProofAxioms ``committed

end NativeProof.LocalCSecondGrant
