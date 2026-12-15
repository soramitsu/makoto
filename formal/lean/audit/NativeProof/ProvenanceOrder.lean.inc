import ProvenanceOwners

/-!
At a call boundary the table and its incoming arguments account for
all owners. Turn the permutation at that boundary into a proof about
each individual operation, preserving the caller's order. No address,
physical serial, or recorded release is an input to this proof.
-/
namespace NativeProof.ProvenanceOrder
open ProvenanceOwners (Owner)

inductive Op where
  | grant (a : Owner)
  | free (a : Owner)
  deriving DecidableEq, Repr

def batch (created released : List Owner) :=
  created.map Op.grant ++ released.map Op.free

def Ordered (live : List Owner) : List Op → Prop
  | [] => live = []
  | .grant a :: xs => a ∉ live ∧ Ordered (a :: live) xs
  | .free a :: xs => ∃ rest, live.Perm (a :: rest) ∧ Ordered rest xs

def width (bank : GrowHeap.Heap) : Owner → Nat
  | .payload p => ((bank p).getD []).length
  | .bucket _ size => size

def Sized (bank : GrowHeap.Heap) (xs : List Op) : Prop :=
  ∀ a, Op.grant a ∈ xs → 0 < width bank a ∧ width bank a ≤ ByteReserve.limit

variable {xs : List Op} {old next created released : List Owner}

theorem reorder (same : old.Perm next) (ok : Ordered next xs) : Ordered old xs := by
  induction xs generalizing old next with
  | nil => change next = [] at ok; subst next; exact same.eq_nil
  | cons x xs ih =>
    cases x with
    | grant a => exact ⟨fun hit => ok.1 (same.subset hit), ih (same.cons a) ok.2⟩
    | free a =>
      obtain ⟨rest, eq, done⟩ := ok
      exact ⟨rest, same.trans eq, done⟩

private theorem drop_all (released : List Owner) (ok : Ordered next xs) :
    Ordered (released ++ next) (released.map Op.free ++ xs) := by
  induction released with
  | nil => exact ok
  | cons a as ih => exact ⟨_, List.Perm.refl _, ih⟩

private theorem issue (once : (old ++ created).Nodup) (ok : Ordered (old ++ created) xs) :
    Ordered old (created.map Op.grant ++ xs) := by
  induction created generalizing old with
  | nil => simpa using ok
  | cons a as ih =>
    have p : (old ++ a :: as).Perm (a :: old ++ as) := List.perm_middle
    have distinct := p.nodup once
    exact ⟨fun hit => (List.nodup_cons.mp distinct).1 (List.mem_append_left _ hit),
      ih distinct (reorder p.symm ok)⟩

theorem prepend (once : (old ++ created).Nodup)
    (balance : (old ++ created).Perm (released ++ next)) (ok : Ordered next xs) :
    Ordered old (batch created released ++ xs) := by
  rw [batch, List.append_assoc]
  exact issue once (reorder balance (drop_all _ ok))

theorem finish (same : old.Perm released) : Ordered old (released.map Op.free) := by
  have endHere : Ordered [] [] := rfl
  simpa using reorder (show old.Perm (released ++ []) by simpa) (drop_all released endHere)

theorem sizes {bank : GrowHeap.Heap}
    (fresh : ∀ a ∈ created, 0 < width bank a ∧ width bank a ≤ ByteReserve.limit)
    (ok : Sized bank xs) : Sized bank (batch created released ++ xs) := by
  intro a hit
  simp [batch] at hit
  exact hit.elim (fresh a) (ok a)

run_cmd do
  checkNativeProofAxioms ``reorder
  checkNativeProofAxioms ``prepend
  checkNativeProofAxioms ``finish
  checkNativeProofAxioms ``sizes

end NativeProof.ProvenanceOrder
