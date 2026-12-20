import LocalCSecondCommitSlots
import LocalCReuseRecordFind

/-!
Resolve the bucket's own storage only after excluding every input
range. The payload owners are still found in the first two slots,
although a third live slot can now exist.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (count used block)
open LocalCReuse (occupantAt ownerID findFirst Plan idOf)
open LocalCRecord (address find checkIndex owner)
open LocalCCandidate (metadata)
open LocalCTest (word Read val_loadWord)

variable {v : Visible} {z : Memory} {base a b : Nat} {key val bs : List Byte}

theorem Settled.storage (h : Settled v z base a b key val bs) :
    (find 8208 0 3).val v z = some (block (count key val)) := by
  generalize eq : count key val = n
  have limit : n ≤ 2 := by
    rw [← eq]
    cases key <;> cases val <;> simp [count,used]
  have live := h.counts.live
  have ptr := h.registered.pointer
  rw [eq] at live ptr
  have earlier (j : Nat) (hj : j < n) :
      ∃ q, word v z (address j) 8 = some q ∧ q ≠ 8208 := by
    have idx : j < count key val := by omega
    obtain ⟨q,_,_,occupant⟩ := occupantAt (a := a) (b := b) idx
    obtain ⟨slot,hi,pos⟩ := h.inputSlot occupant
    exact ⟨q,slot.pointer,by omega⟩
  change word v z (address n) 8 = some 8208 at ptr
  change _ = some (address n)
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · simp [find,checkIndex,Read.val_seq,val_loadWord,live,ptr,Read.val]
  · obtain ⟨_,first,ne⟩ := earlier 0 (by decide)
    simp [find,checkIndex,Read.val_seq,val_loadWord,live,ptr,first,ne,Read.val]
  · obtain ⟨_,first,ne⟩ := earlier 0 (by decide)
    obtain ⟨_,second,neq⟩ := earlier 1 (by decide)
    simp [find,checkIndex,Read.val_seq,val_loadWord,live,ptr,first,ne,second,neq,Read.val]

theorem Settled.resolved (h : Settled v z base a b key val bs) (plan : Plan a b key val) :
    (owner (metadata z 24)).val v z = some (idOf base key) ∧
    (owner (metadata z 7008)).val v z = some (idOf (used base key) val) := by
  have live := h.counts.live
  constructor
  · apply ownerID h.left
    exact fun ne => findFirst live (by omega) (h.left.active ne).registered.pointer
  apply ownerID h.right
  intro nonempty
  have second := (h.right.active nonempty).registered.pointer
  by_cases nil : key = []
  · rw [used,if_pos nil] at second ⊢
    exact findFirst live (by omega) second
  have ne : a ≠ b := by
    have left := List.length_pos_iff.mpr nil
    have right := List.length_pos_iff.mpr nonempty
    have apart := plan.apart
    omega
  rw [count,used,if_neg nonempty,used,if_neg nil] at live
  rw [used,if_neg nil] at second ⊢
  have p : word v z (address 0) 8 = some a := (h.left.active nil).registered.pointer
  have q : word v z (address 1) 8 = some b := second
  change _ = some (address 1)
  simp [find,checkIndex,Read.val_seq,val_loadWord,live,p,q,ne,Read.val]

run_cmd do
  checkNativeProofAxioms ``Settled.storage
  checkNativeProofAxioms ``Settled.resolved

end NativeProof.LocalCSecondGrant
