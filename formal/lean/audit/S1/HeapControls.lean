import HeapProof

/-! A required precondition and several tempting, but invalid,
post-call assumptions. Each test uses the clause interpreter. -/
namespace Makoto.S1.Heap.Contracts.Controls
open Schema

variable {t : Ty} {s : String} {f : Func}

/-- A full vector cannot be pushed into even if the element is unchanged. -/
theorem full (h : record t s .VecPush = some f) :
    ¬ Requires f (.vecPush (α := Nat) ⟨[8],1⟩ 8) := by
  intro proof
  have pre := (requires_iff h).mp proof
  exact Nat.lt_irrefl 1 pre.2

/-- The size addition in the success condition cannot wrap. -/
theorem wrap (h : record t s .VecTryReserve = some f) :
    ¬ Ensures f (.vecTryReserve (α := Nat) ⟨[8],1⟩ usizeMax 1)
      (.reserved true ⟨[8],1⟩) := by
  intro ok
  have post := (ensures_iff h (by exact ⟨⟨by decide,by decide⟩,Nat.le_refl _⟩)).mp ok
  obtain ⟨_,b,w,eq,_,fits,_⟩ := post
  cases eq
  exact (by decide : ¬ 1 + usizeMax ≤ 1) (fits rfl)

/-- Failure cannot consume the payload or enlarge the capacity. -/
theorem refusal (h : record t s .VecTryReserve = some f) :
    ¬ Ensures f (.vecTryReserve (α := Nat) ⟨[8],1⟩ 1 1)
      (.reserved false ⟨[8],2⟩) := by
  intro ok
  have post := (ensures_iff h (by exact ⟨⟨by decide,by decide⟩,by decide⟩)).mp ok
  obtain ⟨_,b,w,eq,_,_,stable⟩ := post
  cases eq
  exact (by decide : (2 : Nat) ≠ 1) (stable rfl)

/-- A swap that reads back the first overwrite would duplicate 8. -/
theorem fresh_read (h : record t s .SliceSwap = some f) :
    ¬ Ensures f (.sliceSwap (α := Nat) [7,8] 0 1) (.slice [8,8]) := by
  intro ok
  have post := (ensures_iff h (by exact ⟨by decide,by decide,by decide⟩)).mp ok
  simp [Post] at post

/-- Closing a gap cannot discard the suffix. The entry element is still
returned correctly here. -/
theorem gap (h : record t s .VecRemove = some f) :
    ¬ Ensures f (.vecRemove (α := Nat) ⟨[7,8,9],3⟩ 1) (.removed 8 ⟨[7],3⟩) := by
  intro ok
  have post := (ensures_iff h (by exact ⟨⟨by decide,by decide⟩,by decide⟩)).mp ok
  simp [Post] at post

/-- Failure is allowed. A successful allocation with a different
specification payload is not. -/
theorem payload {α : Type} {x y : α} (neq : y ≠ x)
    (h : record t s .BoxTryNew = some f) :
    Ensures f (.boxTryNew x) (.allocated none) ∧
    ¬ Ensures f (.boxTryNew x) (.allocated (some y)) := by
  have exactPost := fun r =>
    ensures_iff (op := Call.boxTryNew x) (r := r) h trivial
  rw [exactPost, exactPost]
  simp [Post,Reply.Wf,neq]

end Makoto.S1.Heap.Contracts.Controls
