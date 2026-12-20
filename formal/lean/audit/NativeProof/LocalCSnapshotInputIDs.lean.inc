import LocalCAppendCall

/-!
The two owner_of invocations in record_inputs must return the actual
allocation IDs. Each nonempty descriptor leads to its slot via find,
followed by the size comparisons and ID read. An empty vector returns
zero regardless of the previous allocation count.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (Object used count block heap)
open LocalCAppend (Arguments ident)
open LocalCRecord (Input owner found identity)
open LocalCCandidate (metadata)
open LocalCTest (Read val_loadWord)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

variable {v : Visible} {m : Memory} {i a n r : Nat} {key val bs : List Byte}

theorem actualID (env : Input v m n 1) (obj : Object v m i a bs)
    (registered : used i bs ≤ n) :
    (owner (metadata m a)).val v m = some (ident i bs) := by
  by_cases nil : bs = []
  · subst bs
    rw [obj.fields]
    rfl
  have len := List.length_pos_iff.mpr nil
  have h := obj.reg nil
  have available := h.size
  have id := h.identity
  change LocalCTest.word v m (LocalCRecord.address i+8) 8 = some bs.length at available
  change LocalCTest.word v m (LocalCRecord.address i+16) 8 = some (i+1) at id
  rw [used,if_neg nil] at registered
  rw [obj.fields,ident,if_neg nil,LocalCPrepare.address,if_neg nil,owner,
    if_neg (Nat.ne_of_gt len),Read.val_seq]
  have search := found env (i := i) (by omega)
  change (LocalCRecord.find (heap i) 0 2).val v m = _ at search
  rw [search]
  simp [identity,Read.val_seq,val_loadWord,available,obj.limit,id]

theorem inputIDs (env : Input v m (count key val) 1) (obj : Arguments v m key val r) :
    (LocalCRecord.key (metadata m 24)).val v m = some (ident 0 key) ∧
    (owner (metadata m 7008)).val v m = some (ident (used 0 key) val) := by
  have bound : used 0 key ≤ count key val := by
    change used 0 key ≤ if val = [] then used 0 key else used 0 key + 1
    split <;> omega
  have first := actualID env obj.left bound
  exact ⟨by simp [LocalCRecord.key,Read.val_seq,val_loadWord,env.drops,first],
    actualID env obj.right (Nat.le_refl _)⟩

run_cmd do
  checkNativeProofAxioms ``actualID
  checkNativeProofAxioms ``inputIDs

end NativeProof.LocalCSnapshot
