import audit.NativeProof.StorageColumns
import audit.NativeProof.ScalarConstruction

namespace NativeProof.SequenceRoots

/-- A scalar already has its integer representation. A list's coordinate
contains its length, independently of its element carrier. -/
inductive Binding (α : Type) where
  | scalar (value : Int)
  | sequence (values : List α)

def word : Binding α → Int
  | .scalar n => n
  | .sequence xs => xs.length

structure Recorded where
  gate : Nat
  binder : Nat
  slot : Nat
  size : Nat

/-- The coordinates are in first-use order. The graph can already contain
nodes appended after the first visit to the binder. -/
def RecordedAt (env : Nat → Binding α) (ids : List Nat)
    (graph : ScalarConstruction.Graph Row) (r : Recorded) : Prop :=
  ∃ xs, env r.binder = .sequence xs ∧ xs.length = r.size ∧
    ids[r.slot]? = some r.binder ∧ graph[r.gate]? = some (.atom (StorageColumns.basis (r.slot + 1)))

theorem from_allocation (env : Nat → Binding α) (before after : List Nat)
    (unique : before.Nodup) (binder capacity slot gate : Nat)
    (allocated : ScalarDag.allocate before binder capacity = some (after, slot))
    (source : env binder = .sequence xs)
    (node : graph[gate]? = some (.atom (StorageColumns.basis (slot + 1)))) :
    RecordedAt env after graph ⟨gate, binder, slot, xs.length⟩ := by
  exact ⟨xs, source, rfl, (ScalarDag.allocation before after binder capacity slot unique allocated).2.1, node⟩

theorem after_append (env : Nat → Binding α) (ids : List Nat) (r : Recorded)
    (seen : RecordedAt env ids graph r) (moreIds : List Nat) (moreNodes : ScalarConstruction.Graph Row) :
    RecordedAt env (ids ++ moreIds) (graph ++ moreNodes) r := by
  obtain ⟨xs, src, size, member, node⟩ := seen
  exact ⟨xs, src, size, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp member).choose).trans member,
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp node).choose).trans node⟩

/-- Derive the scheduler's length-root premise from the source valuation,
the column allocated to that binder, and the actual graph node at its ID. -/
theorem length_roots (env : Nat → Binding α) (ids : List Nat) (unused : List Int)
    (graph : ScalarConstruction.Graph Row) (m : Nat → Bool) (rs : List Recorded)
    (valid : ScalarNodes.valid (fun row => decide (0 ≤ value row (ids.map (word ∘ env) ++ unused))) m graph)
    (reads : ∀ r ∈ rs, RecordedAt env ids graph r) :
    ∀ l ∈ rs.map (fun r => (r.gate,r.size)), m l.1 = decide (0 ≤ (l.2 : Int)) := by
  intro l hl
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
  obtain ⟨xs, src, size, member, node⟩ := reads r hr
  obtain ⟨col, lookup⟩ := List.getElem?_eq_some_iff.mp member
  have coord : StorageColumns.basis (r.slot + 1) = ScalarDag.coordinate (r.slot) := by
    funext j
    simp [StorageColumns.basis, StorageColumns.writeBasis, StorageColumns.constant,
      StorageColumns.clearTail, ScalarDag.coordinate]
  have inside : r.slot < (ids.map (word ∘ env)).length := by simpa using col
  have n := ScalarDag.coordinate_value (ids.map (word ∘ env) ++ unused) r.slot (by simp; omega)
  rw [List.getElem_append_left inside] at n
  have atRoot := valid _ _ node
  simpa [ScalarNodes.meaning, coord, n, lookup, src, word, size] using atRoot

end NativeProof.SequenceRoots
