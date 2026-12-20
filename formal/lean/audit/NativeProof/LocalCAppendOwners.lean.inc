import LocalCAppendOutcome
import LocalCRecordFind

/-!
Recover the owner IDs from the freshly stored pair. The registry now
has an additional live block. Each nonempty input still resolves in
the first two slots. The bucket itself can require a third probe.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Visible Memory Byte Cell window)
open LocalCPrepare (count used address block heap Object Registered)
open LocalCEntry (chain)
open LocalCRecord (find checkIndex identity owner)
open LocalCCandidate (metadata)
open LocalCInput (Write descriptor)
open LocalCTest (word Read val_loadWord)
open LocalCHash (bucket encode)

attribute [local irreducible] LocalCImages.scalar LocalCDecision.data

variable {v : Visible} {t : Memory} {key val bs : List Byte} {i j a r : Nat}

theorem Result.registry (h : Result v t key val r) (pos : i < count key val) :
    word v t (block i) 8 = some (heap i) := by
  have l := h.inputs.left
  have b := h.inputs.right
  by_cases nil : val = []
  · simp only [count,used,if_pos nil] at pos
    by_cases empty : key = []
    · rw [if_pos empty] at pos
      omega
    rw [if_neg empty] at pos
    have eq : i = 0 := by omega
    subst i
    exact (l.reg empty).pointer
  by_cases hit : i = used 0 key
  · subst i
    exact (b.reg nil).pointer
  change i < (if val = [] then used 0 key else used 0 key + 1) at pos
  rw [if_neg nil] at pos
  have left : i < used 0 key := by omega
  unfold used at left
  split at left
  · omega
  · rename_i nonempty
    have eq : i = 0 := by omega
    subst i
    exact (l.reg nonempty).pointer

theorem Result.storage (h : Result v t key val r) :
    (find 8208 0 3).val v t = some (block (count key val)) := by
  generalize eq : count key val = n
  have limit : n ≤ 2 := by
    rw [← eq]
    unfold count used
    split <;> split <;> decide
  have live := h.inputs.counts.live
  have ptr := h.inputs.block.pointer
  rw [eq] at live ptr
  have earlier (j : Nat) (hj : j < n) :
      word v t (LocalCRecord.address j) 8 = some (8192 + 8*j) :=
    h.registry (by omega)
  change word v t (LocalCRecord.address n) 8 = some 8208 at ptr
  change _ = some (LocalCRecord.address n)
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · simp [find,checkIndex,Read.val_seq,val_loadWord,live,ptr,Read.val]
  · simp [find,checkIndex,Read.val_seq,val_loadWord,live,ptr,earlier 0 (by decide),Read.val]
  · simp [find,checkIndex,Read.val_seq,val_loadWord,live,ptr,earlier 0 (by decide),
      earlier 1 (by decide),Read.val]

theorem Result.ownerOf (h : Result v t key val r) (obj : Object v t i a bs)
    (lt : bs ≠ [] → i < count key val)
    (fields : metadata t j = ⟨address i bs,bs.length,bs.length⟩) :
    (owner (metadata t j)).val v t = some (ident i bs) := by
  rw [fields]
  by_cases nil : bs = []
  · subst bs
    rfl
  have idx := lt nil
  have upper : count key val ≤ 2 := by
    unfold count used
    split <;> split <;> decide
  have reg := obj.reg nil
  have head (k : Nat) (ok : k < count key val) :
      word v t (LocalCRecord.address k) 8 = some (8192 + 8*k) := h.registry ok
  have first := head 0 (by omega)
  have found : (find (8192+8*i) 0 2).val v t = some (LocalCRecord.address i) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp [find,checkIndex,Read.val_seq,val_loadWord,h.inputs.counts.live,first,Read.val]
    · have more : 1 < count key val + 1 := by omega
      simp [find,checkIndex,Read.val_seq,val_loadWord,h.inputs.counts.live,first,head 1 idx,
        more,Read.val]
  have pos := List.length_pos_iff.mpr nil
  rw [address,if_neg nil,heap,owner,if_neg (Nat.ne_of_gt pos),Read.val_seq,found]
  have size : word v t (LocalCRecord.address i+8) 8 = some bs.length := reg.size
  have id : word v t (LocalCRecord.address i+16) 8 = some (i+1) := reg.identity
  simp [identity,Read.val_seq,val_loadWord,size,id,obj.limit,ident,nil]

theorem Result.payloadOwners (h : Result v t key val r) :
    (owner (metadata t 8208)).val v t = some (ident 0 key) ∧
    (owner (metadata t 8232)).val v t = some (ident (used 0 key) val) := by
  obtain ⟨k,b⟩ := LocalCDispatch.separate
    (a := 8208) (t := t) (xs := descriptor (address 0 key) key.length)
    (ys := descriptor (address (used 0 key) val) val.length)
    (by change window t ⟨8208,(LocalCDispatch.pair key val).length⟩ = _
        rw [LocalCDispatch.width]
        exact h.entry)
  rw [LocalCInput.width] at b
  have left : Write t t 8208 (descriptor (address 0 key) key.length) := ⟨k,fun _ _ => rfl⟩
  have right : Write t t 8232 (descriptor (address (used 0 key) val) val.length) :=
    ⟨b,fun _ _ => rfl⟩
  have l := h.inputs.left.limit
  have n := h.inputs.right.limit
  have idx : used 0 key ≤ 1 := by unfold used;split <;> decide
  constructor
  · apply h.ownerOf h.inputs.left
    · intro pos
      unfold count used
      rw [if_neg pos]
      split <;> decide
    exact (left.header (by unfold address heap;split <;> omega) (by omega)).2
  · apply h.ownerOf h.inputs.right
    · intro pos
      unfold count
      change used 0 key < if val = [] then used 0 key else used 0 key+1
      rw [if_neg pos]
      omega
    exact (right.header (by unfold address heap;split <;> omega) (by omega)).2

run_cmd do
  checkNativeProofAxioms ``Result.registry
  checkNativeProofAxioms ``Result.storage
  checkNativeProofAxioms ``Result.ownerOf
  checkNativeProofAxioms ``Result.payloadOwners

end NativeProof.LocalCAppend
