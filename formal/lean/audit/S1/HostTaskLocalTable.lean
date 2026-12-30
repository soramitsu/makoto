import Tasks

/-! A local step may be delayed by an arbitrary number of other
    turns. The two executions retain the same cells, fresh indices
    and other threads until the pending turn runs. -/
namespace Makoto.S1.Tasks.Local
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {Q V F : Type} {i t j u : Nat} {v q w : Q} {r : Pool Q V}

inductive Lag (i t : Nat) (v q : Q) : State Q V F → State Q V F → Prop where
  | same (z) : Lag i t v q z z
  | waiting {r : Pool Q V} (live : r.tasks.read i = some (.live t v))
      (bound : i < r.tasks.next) :
      Lag i t v q (.running r) (.running (r.resume i t q))

theorem exchange {α : Type} (a : Table α) (diff : j ≠ i) (x y : Option α) :
    (a.put i x).put j y = (a.put j y).put i x := by
  suffices h : ((a.put i x).put j y).read = ((a.put j y).put i x).read by
    simp only [Table.put] at h ⊢
    rw [h]
  funext k
  by_cases eq : k = j
  · subst k
    simp [Table.put,diff]
  simp [Table.put,eq]

theorem push {α : Type} (a : Table α) (bound : i < a.next) (x : Option α) (y : α) :
    (a.put i x).push y = (a.push y).put i x := by
  have neq : a.next ≠ i := Nat.ne_of_gt bound
  unfold Table.push
  change (⟨a.next+1,((a.put i x).put a.next (some y)).read⟩ : Table α) = _
  rw [exchange a neq]
  rfl

theorem kept (live : r.tasks.read i = some (.live t v)) (bound : i < r.tasks.next)
    (diff : j ≠ i) (out : Option (Thread Q V)) (cells : Table (Cell V)) (q : Q) :
    Lag (F := F) i t v q (.running ⟨r.tasks.put j out,cells⟩)
      (.running ⟨(r.tasks.put i (some (.live t q))).put j out,cells⟩) := by
  rw [exchange _ diff]
  exact .waiting (by simp [Table.put,Ne.symm diff,live]) bound

#print axioms exchange
#print axioms push
#print axioms kept
end Makoto.S1.Tasks.Local
