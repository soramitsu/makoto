import Makoto.NativeLoops
import Lean

/-! Fault freedom and the postcondition of a pointwise source loop under worker
scheduling. Immutable inputs and scalar parameters can be captured in `eval`.
An in-place input supplies its old value at the current index. The backend's
per-stream independence guard justifies this latter model (see MultiMap.preserves_reads). -/
namespace Makoto.NativeLoops

def checkedStore {α : Type} (eval : Nat → α → Option α) (m : Nat → α) (i : Nat) :
    Option (Nat → α) := do
  let v ← eval i (m i)
  return fun x => if x = i then v else m x

private theorem checked_map_post {α : Type} (eval : Nat → α → Option α)
    (post initial : Nat → α) (order : List Nat) (unique : order.Nodup)
    (proved : ∀ i ∈ order, eval i (initial i) = some (post i)) :
    order.foldlM (checkedStore eval) initial =
      some (fun x => if x ∈ order then post x else initial x) := by
  induction order generalizing initial with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have value : checkedStore eval initial i = some (fun x => if x = i then post i else initial x) := by
      simp [checkedStore, proved i (by simp)]
    rw [List.foldlM_cons, value]
    change rest.foldlM (checkedStore eval) (fun x => if x = i then post i else initial x) = _
    rw [ih _ tail (by
      intro j hj
      have ne : j ≠ i := fun eq => fresh (eq ▸ hj)
      simpa [ne] using proved j (List.mem_cons_of_mem i hj))]
    congr 1
    funext x
    by_cases done : x ∈ rest <;> by_cases same : x = i <;> simp_all

/-- Proving the checked expression returns the specified value for every scalar index
implies every interleaving of the dispatched chunks completes without a fault, has that
value at every output index and preserves the rest of memory. -/
theorem dispatched_checked_post {α : Type} (eval : Nat → α → Option α)
    (post initial : Nat → α) {count chunks : Nat} (hc : 0 < chunks)
    {workers schedule : List Nat} (once : workers.Perm (List.range chunks))
    (interleaving : schedule.Perm (workers.flatMap (chunkIndices count chunks)))
    (proved : ∀ i < count, eval i (initial i) = some (post i)) :
    schedule.foldlM (checkedStore eval) initial =
      some (fun x => if x < count then post x else initial x) := by
  have allIndices := interleaving.trans (dispatched_indices hc once)
  have inside (i : Nat) : i ∈ schedule ↔ i < count := allIndices.mem_iff.trans List.mem_range
  simpa only [inside] using checked_map_post eval post initial schedule
    (allIndices.nodup_iff.mpr List.nodup_range) (fun i hi => proved i ((inside i).mp hi))

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in ← collectAxioms ``dispatched_checked_post do
    unless allowed.contains name do throwError "unadmitted assumption {name}"

end Makoto.NativeLoops
