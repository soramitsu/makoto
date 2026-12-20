import LocalCAppendOwners

/-!
The three identities read from the owner record exhaust the live
allocation IDs after removing the two possible zero sentinels.
The physical ID fields agree with find and owner_of on the table.
The retained argument also remains a valid lookup key at this point.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (count used address heap block)
open LocalCEntry (x)
open LocalCHash (bucket encode)
open LocalCTest (word)
open LocalCRecord (owner find)
open LocalCCandidate (metadata)
open LocalCInput (Write)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {t : Memory} {key val : List Byte} {r : Nat}

def liveIDs (key val : List Byte) :=
  [ident 0 key,ident (used 0 key) val,count key val + 1].filter (· != 0)

theorem exactIDs (key val : List Byte) :
    liveIDs key val = (List.range (count key val+1)).map Nat.succ := by
  by_cases k : key = [] <;> by_cases b : val = [] <;>
    simp only [liveIDs,ident,count,used,k,b,if_true,if_false] <;> rfl

theorem Result.pairIDs (h : Result v t key val r) :
    word v t (parent key+24) 8 = some (ident 0 key) ∧
    word v t (parent key+32) 8 = some (ident (used 0 key) val) := by
  have bound := parentBound key
  have stat := h.inputs.counts.s
  obtain ⟨left,right⟩ := LocalCDispatch.separate
    (a := parent key+24) (t := t) (xs := encode (ident 0 key))
    (ys := encode (ident (used 0 key) val))
    (by change LocalCFrame.window t ⟨_,(LocalCCommit.ids key val).length⟩ = _
        rw [LocalCCommit.width]
        exact h.identities)
  have k : Write t t (parent key+24) (encode (ident 0 key)) := ⟨left,fun _ _ => rfl⟩
  have b : Write t t (parent key+32) (encode (ident (used 0 key) val)) := ⟨right,fun _ _ => rfl⟩
  exact ⟨k.word (stat.pub (by omega)) (by unfold ident;split <;> decide),
    b.word (stat.pub (by omega)) (by unfold ident used;split <;> first | decide | (split <;> decide))⟩

theorem Result.agreement (h : Result v t key val r) :
    (owner (metadata t 8208)).val v t = word v t (parent key+24) 8 ∧
    (owner (metadata t 8232)).val v t = word v t (parent key+32) 8 ∧
    (find 8208 0 3).val v t = some (block (count key val)) ∧
    word v t (parent key) 8 = word v t (block (count key val)+16) 8 ∧
    liveIDs key val = (List.range (LocalCImages.scalar t 864 8)).map Nat.succ := by
  have size := (LocalCBucketEnd.initializedWord h.inputs.counts.live).2
  exact ⟨h.payloadOwners.1.trans h.pairIDs.1.symm,h.payloadOwners.2.trans h.pairIDs.2.symm,
    h.storage,h.ownerWords.head.trans h.inputs.block.identity.symm,by rw [size,exactIDs]⟩

theorem Result.query (h : Result v t key val r) :
    LocalCEntry.Input v t (address 0 key) 1 key := by
  have obj := h.inputs.left
  have s := h.inputs.counts.s
  have limit := obj.limit
  have bound : address 0 key + key.length ≤ 8208 := by
    unfold address heap
    split <;> omega
  exact ⟨s.pub (by decide),s.space (by decide),h.inputs.flag,obj.live,obj.fields,limit,
    by omega,fun nil => if_pos nil,fun ne => by rw [address,if_neg ne];decide,
    s.pub bound,obj.bytes,obj.value⟩

theorem Result.admitted (h : Result v t key val r) :
    LocalCLookup.Entry v t x ∧ LocalCLookup.Tail v t x 1 ∧ LocalCEntry.Fits t 1 ∧
    x.slot t = (bucket key).val ∧ x.info t = ⟨8208,1,1⟩ ∧
    LocalCDecision.data t 8208 = LocalCDecision.data t 24 := by
  obtain ⟨entry,tail,slot,room⟩ := LocalCEntry.established h.query h.all (h.available _ _)
  refine ⟨entry,tail,room,slot,?_,h.keyBytes.trans h.query.value.symm⟩
  change LocalCEntry.image t (x.slot t) = _
  rw [slot]
  exact h.bucketWords.fields

run_cmd do
  checkNativeProofAxioms ``exactIDs
  checkNativeProofAxioms ``Result.pairIDs
  checkNativeProofAxioms ``Result.agreement
  checkNativeProofAxioms ``Result.query
  checkNativeProofAxioms ``Result.admitted

end NativeProof.LocalCAppend
