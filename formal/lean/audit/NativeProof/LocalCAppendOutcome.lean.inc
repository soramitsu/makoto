import LocalCAppendReturned
import LocalCDispatchTable
import LocalCCommit

/-!
Join the child entry and parent owner writes. The key payload and
value payload occupy the actual input allocations. The bucket
allocation follows them in the registry, and the other three
buckets and owners still have zero headers.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte inside window Cell)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run count Same block event)
open LocalCEntry (cell chain Words Written All Available)
open LocalCCommit (ids)
open LocalCHash (bucket)
open LocalCTableInit (Zero)
open LocalCDecision (data)
open LocalCTest (word)

attribute [local irreducible] LocalCImages.scalar data

def parent (key : List Byte) := chain (bucket key).val

structure Result (v : Visible) (z : Memory) (key val : List Byte) (r : Nat) : Prop where
  inputs : Persistent v z key val r
  outside : word v z 880 4 = some 0
  bucketWords : Words v z (target key) 8208 1
  ownerWords : Words v z (parent key) (count key val+1) 1
  entry : window z ⟨8208,48⟩ = (LocalCDispatch.pair key val).map Cell.byte
  identities : window z ⟨parent key+24,16⟩ = (ids key val).map Cell.byte
  other : ∀ i, i < 4 → i ≠ (bucket key).val → Zero z (cell i) 24 ∧ Zero z (chain i) 24
  all : All v z
  available : ∀ flag bs, Available z flag bs
  keyBytes : data z 8208 = key
  valueBytes : data z 8232 = val

abbrev Commit (v : Visible) (w z : Memory) (key val : List Byte) :=
  Written v w z (parent key) (count key val+1) (parent key+24) (ids key val)

variable {m u t w z : Memory} {v : Visible} {key val : List Byte} {r : Nat}

theorem parentBound (key : List Byte) : 256 ≤ parent key ∧ parent key + 40 ≤ 864 := by
  have := (bucket key).isLt
  unfold parent chain
  omega

theorem rest (h : Sent v m u t w key val r) (write : Commit v w z key val)
    (i : Nat) (idx : i < 4) (different : i ≠ (bucket key).val) :
    Zero z (cell i) 24 ∧ Zero z (chain i) 24 := by
  have size := LocalCCommit.width key val
  have hit := (bucket key).isLt
  have low : cell i+24 ≤ 160 := by unfold cell;omega
  have high : chain i+24 ≤ 864 := by unfold chain;omega
  constructor
  · intro j hj
    rw [write.frame,h.result.same,h.added.child.frame,
      grantFrame h.call h.added.allocation _ (by omega)]
    · exact LocalCEntry.zeroPart h.call.args.table (by unfold cell;omega) low j hj
    all_goals first | omega | (simp only [inside,parent,chain,target,cell,size];omega)
  · intro j hj
    rw [write.frame]
    · exact LocalCEntry.zeroPart h.owners (by unfold chain;omega) high j hj
    all_goals simp only [inside,parent,chain,size];omega

theorem finishStable (h : Sent v m u t w key val r) (write : Commit v w z key val) :
    Stable u z := by
  have bounds := parentBound key
  intro j hj
  rw [write.frame]
  · exact h.stable j hj
  all_goals simp only [inside,LocalCCommit.width];omega

theorem result (h : Sent v m u t w key val r) (write : Commit v w z key val) :
    Result v z key val r := by
  have bounds := parentBound key
  have low := targetBound key
  have live := persist h.call h.added.allocation
    (h.added.child.map.trans (h.result.mapped.trans write.map)) (finishStable h write)
  have keep {a n : Nat} (far : a+n ≤ 256 ∨ 884 ≤ a) : Same t z a n := by
    intro j hj
    rw [write.frame,h.result.same]
    all_goals first | omega | (simp only [inside,LocalCCommit.width];omega)
  have table := h.added.child.words.after (keep (by omega))
  have bytes := h.added.child.bytes
  rw [LocalCDispatch.width] at bytes
  have entry := (LocalCHash.Same.image (keep (a := 8208) (n := 48) (by decide))).trans bytes
  have owners := write.bytes
  rw [LocalCCommit.width] at owners
  have outside : Same w z 880 4 := by
    intro j hj
    apply write.frame <;> simp only [inside,LocalCCommit.width] <;> omega
  obtain ⟨all,available,keyRead,valRead⟩ := LocalCDispatch.populated live.counts.s live.left
    live.right h.call.args.grant.exposed entry table write.words (rest h write)
  exact ⟨live,outside.wordAt h.result.outside,table,write.words,entry,owners,
    rest h write,all,available,keyRead,valRead⟩

theorem commit (p : Policy) (h : Sent v m u t w key val r) :
    ∃ z, Run v p (LocalCCommit.program v) w z ∧ Commit v w z key val ∧ Result v z key val r := by
  have a := h.details
  obtain ⟨z,run,write⟩ := LocalCCommit.committed p a.counts.s a.lookup a.flag
    a.id a.keyID a.valID h.owners
  exact ⟨z,run,write,result h write⟩

run_cmd do
  checkNativeProofAxioms ``parentBound
  checkNativeProofAxioms ``rest
  checkNativeProofAxioms ``finishStable
  checkNativeProofAxioms ``result
  checkNativeProofAxioms ``commit

end NativeProof.LocalCAppend
