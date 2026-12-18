import TransferBytesLayout
import TransferPlan

/-!
Carry the live part of a bucket from one byte operation to the next.
Here each component of a pair is a complete packed descriptor. There
is no assumption about the previous contents of the spare capacity.
The frame properties cover that capacity and any unrelated allocations.
The caller supplies the live ranges for all nonempty transfers.
-/
namespace NativeProof.TransferBytesChain
open TransferBytes (Memory Holds Outside Copied Written move write bytes)
open TransferPlan (Chain fields)

def Stored (h : Memory) (p : Nat) (xs : Chain) := Holds h p (fields xs)

variable {h after : Memory} {p q k v n dst : Nat} {xs left right : Chain}

theorem count (xs : Chain) : (fields xs).length * 24 = xs.length * 48 := by
  unfold fields
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    omega

theorem split (h : Memory) (p : Nat) (left right : Chain) :
    Stored h p (left ++ right) ↔ Stored h p left ∧ Stored h (p+left.length*48) right := by
  have eq : bytes (fields (left ++ right)) = bytes (fields left) ++ bytes (fields right) := by
    simp only [bytes, fields, List.flatMap_append]
  unfold Stored Holds
  rw [eq, TransferBytesLayout.split, TransferBytes.size, count]

theorem pair (h : Memory) (p k v : Nat) :
    Stored h p [(k,v)] ↔ Holds h p [k] ∧ Holds h (p+24) [v] := by
  change Holds h p ([k] ++ [v]) ↔ _
  have eq : bytes ([k] ++ [v]) = bytes [k] ++ bytes [v] := List.flatMap_append
  unfold Holds
  rw [eq, TransferBytesLayout.split, TransferBytes.size]
  rfl

theorem preserve (before : Stored h p xs) (frame : Outside h after dst n)
    (apart : p+xs.length*48 ≤ dst ∨ dst+n ≤ p) : Stored after p xs := by
  apply TransferBytesLayout.keep before frame
  rwa [TransferBytes.size, count]

-- The new allocation receives a copy of every entry. The old buffer
-- is unchanged up to the separate release event.
theorem grow (before : Stored h p xs)
    (apart : q+xs.length*48 ≤ p ∨ p+xs.length*48 ≤ q) :
    Copied h q p (xs.length*48) (fields xs) ∧
    Stored (move h q p (xs.length*48)) q xs ∧
    Stored (move h q p (xs.length*48)) p xs := by
  have copied := TransferBytes.transfer (dst := q) before (count xs).symm rfl
  exact ⟨copied, copied.installed, preserve before copied.frame apart.symm⟩

theorem append (before : Stored h p xs) (k v : Nat) :
    Written h (p+xs.length*48) 48 [k,v] ∧
    Stored (write h (p+xs.length*48) [k,v]) p (xs ++ [(k,v)]) := by
  have placed := TransferBytes.store (h := h) (dst := p+xs.length*48)
    (xs := [k,v]) (n := 48) rfl rfl
  rw [split]
  exact ⟨placed, preserve before placed.frame (Or.inl (Nat.le_refl _)), placed.installed⟩

-- After a successful growth the append consumes the first unused
-- slot of the new buffer. The physical tail stays outside both writes.
theorem grow_append (before : Stored h p xs)
    (apart : q+xs.length*48+48 ≤ p ∨ p+xs.length*48 ≤ q) (k v : Nat) :
    let copied := move h q p (xs.length*48)
    let result := write copied (q+xs.length*48) [k,v]
    Stored copied q xs ∧ Stored copied p xs ∧
    Stored result q (xs ++ [(k,v)]) ∧ Outside h result q (xs.length*48+48) := by
  obtain ⟨copied, ready, old⟩ := grow (q := q) before (by omega)
  obtain ⟨placed, done⟩ := append ready k v
  exact ⟨ready, old, done, fun j outside =>
    (placed.frame j (by omega)).trans (copied.frame j (by omega))⟩

private theorem cuts (before : Stored h p (left ++ [(k,v)] ++ right)) :
    Stored h p left ∧ Stored h (p+left.length*48) [(k,v)] ∧
    Stored h (p+(left.length+1)*48) right := by
  rw [split, split] at before
  simpa only [List.length_append, List.length_singleton, and_assoc] using before

-- Save the previous value before changing only its 24-byte field.
theorem replace (before : Stored h p (left ++ [(k,v)] ++ right)) (newValue : Nat) :
    let dst := p+left.length*48+24
    Holds h dst [v] ∧ Written h dst 24 [newValue] ∧
    Stored (write h dst [newValue]) p (left ++ [(k,newValue)] ++ right) := by
  obtain ⟨first, old, tail⟩ := cuts before
  obtain ⟨key, value⟩ := (pair _ _ _ _).mp old
  have placed := TransferBytes.store (h := h) (dst := p+left.length*48+24)
    (xs := [newValue]) (n := 24) rfl rfl
  refine ⟨value, placed, ?_⟩
  rw [split, split, pair, List.length_append, List.length_singleton]
  refine ⟨⟨preserve first placed.frame (by omega), ?_, placed.installed⟩,
    preserve tail placed.frame (by omega)⟩
  apply TransferBytesLayout.keep key placed.frame
  rw [TransferBytes.size, List.length_singleton]
  omega

-- The saved pair may be overwritten by the shift. Only the new live
-- prefix is claimed, even though the old last entry's bytes remain.
theorem erase (before : Stored h p (left ++ [(k,v)] ++ right)) :
    let dst := p+left.length*48
    let src := p+(left.length+1)*48
    let n := right.length*48
    Holds h dst [k,v] ∧ Copied h dst src n (fields right) ∧
    Stored (move h dst src n) p (left ++ right) := by
  obtain ⟨first, old, tail⟩ := cuts before
  have shifted := TransferBytes.transfer (dst := p+left.length*48) tail (count right).symm rfl
  refine ⟨old, shifted, ?_⟩
  rw [split]
  exact ⟨preserve first shifted.frame (Or.inl (Nat.le_refl _)), shifted.installed⟩

theorem remove_last (before : Stored h p (left ++ [(k,v)])) :
    let dst := p+left.length*48
    let src := p+(left.length+1)*48
    Holds h dst [k,v] ∧ move h dst src 0 = h ∧ Stored h p left := by
  obtain ⟨front, last⟩ := (split _ _ _ _).mp before
  exact ⟨last, (TransferBytes.zero _ _ _).1, front⟩

run_cmd do
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``split
  checkNativeProofAxioms ``pair
  checkNativeProofAxioms ``preserve
  checkNativeProofAxioms ``grow
  checkNativeProofAxioms ``append
  checkNativeProofAxioms ``grow_append
  checkNativeProofAxioms ``replace
  checkNativeProofAxioms ``erase
  checkNativeProofAxioms ``remove_last

end NativeProof.TransferBytesChain
