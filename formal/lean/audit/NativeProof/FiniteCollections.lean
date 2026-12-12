import audit.NativeProof.ServicePrelude

/-!
The finite collection evaluator keeps the last value of each key. An update
filters out the previous entry before appending the new entry. Prove the
algorithm on mathematical keys and values. The recognizer must still justify
that each concrete literal comparison agrees with equality of these values.
-/
namespace NativeProof.FiniteCollections
open Makoto.V2
open scoped Classical

variable {α β : Type} {m : α → Option β} {xs : List (α × β)}

def represents (m : α → Option β) (xs : List (α × β)) : Prop :=
  (xs.map Prod.fst).Nodup ∧ ∀ k v, Map.get m k = some v ↔ (k, v) ∈ xs

noncomputable def without (xs : List (α × β)) (k : α) : List (α × β) :=
  xs.filter fun p => decide (p.1 ≠ k)

theorem empty : represents (@Map.empty α β) [] := by
  simp [represents, Map.empty, Map.get]

theorem remove (h : represents m xs) (k : α) :
    represents (Map.remove m k) (without xs k) := by
  constructor
  · exact h.1.sublist ((List.filter_sublist (p := fun p : α × β => decide (p.1 ≠ k))
      (l := xs)).map Prod.fst)
  · intro j v
    rw [ServicePrelude.lookup_remove]
    by_cases eq : j = k <;> simp [without, eq, h.2]

theorem insert (h : represents m xs) (k : α) (v : β) :
    represents (Map.insert m k v) (without xs k ++ [(k, v)]) := by
  constructor
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨(remove h k).1, by simp, ?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨⟨j, w⟩, mem, rfl⟩ := List.mem_map.mp ha
    exact (of_decide_eq_true (List.mem_filter.mp mem).2) (List.mem_singleton.mp hb)
  · intro j w
    rw [ServicePrelude.lookup_insert]
    by_cases eq : j = k <;> simp [without, eq, h.2, eq_comm (a := v)]

theorem domain (h : represents m xs) :
    Set.listing (Map.dom m) (xs.map Prod.fst) := by
  refine ⟨h.1, fun k => ?_⟩
  change (Map.get m k).isSome = true ↔ _
  constructor
  · intro hit
    cases eq : Map.get m k with
    | none => simp [eq] at hit
    | some v => exact List.mem_map.mpr ⟨(k, v), (h.2 k v).mp eq, rfl⟩
  · intro hit
    obtain ⟨⟨j, v⟩, mem, rfl⟩ := List.mem_map.mp hit
    rw [(h.2 j v).mpr mem]
    rfl

theorem length (h : represents m xs) : Map.len m = (xs.length : Int) := by
  rw [Map.len, ServicePrelude.listed_length (domain h), List.length_map]

theorem map_guard (h : represents m xs) (P : α → β → Prop) :
    (∀ k v, Map.get m k = some v → P k v) ↔ (∀ k v, (k, v) ∈ xs → P k v) := by
  simp only [h.2]

theorem set_guard {s : α → Bool} {keys : List α} (h : Set.listing s keys) (P : α → Prop) :
    (∀ k, Set.contains s k = true → P k) ↔ (∀ k ∈ keys, P k) := by
  simp only [Set.contains, h.2]

noncomputable def erase (keys : List α) (k : α) := keys.filter fun j => decide (j ≠ k)

theorem set_remove {s : α → Bool} {keys : List α} (h : Set.listing s keys) (k : α) :
    Set.listing (Set.remove s k) (erase keys k) := by
  refine ⟨h.1.sublist List.filter_sublist, fun j => ?_⟩
  by_cases eq : j = k <;> simp [Set.remove, erase, eq, h.2]

theorem set_insert {s : α → Bool} {keys : List α} (h : Set.listing s keys) (k : α) :
    Set.listing (Set.insert s k) (erase keys k ++ [k]) := by
  constructor
  · rw [List.nodup_append]
    refine ⟨(set_remove h k).1, by simp, ?_⟩
    intro a ha b hb eq
    subst b
    exact (of_decide_eq_true (List.mem_filter.mp ha).2) (List.mem_singleton.mp hb)
  · intro j
    by_cases eq : j = k <;> simp [Set.insert, erase, eq, h.2]

private theorem same_entries {γ : Type} {as bs : List γ} (nd : as.Nodup)
    (size : as.length = bs.length) (sub : ∀ p ∈ as, p ∈ bs) (p : γ) :
    p ∈ as ↔ p ∈ bs := by
  refine ⟨sub p, fun mem => ?_⟩
  apply Classical.byContradiction
  intro missing
  have le := ServicePrelude.size_le (List.nodup_cons.mpr ⟨missing, nd⟩) (ys := bs) (by
    intro q h
    rcases List.mem_cons.mp h with rfl | rest
    · exact mem
    · exact sub q rest)
  simp only [List.length_cons] at le
  omega

theorem set_eq {s t : α → Bool} {as bs : List α}
    (h : Set.listing s as) (g : Set.listing t bs) :
    s = t ↔ (as.length = bs.length ∧ ∀ k ∈ as, k ∈ bs) := by
  constructor
  · rintro rfl
    have size := (ServicePrelude.listed_length h).symm.trans (ServicePrelude.listed_length g)
    exact ⟨by omega, fun k mem => (g.2 k).mp ((h.2 k).mpr mem)⟩
  · rintro ⟨size, sub⟩
    funext k
    have same := (h.2 k).trans ((same_entries h.1 size sub k).trans (g.2 k).symm)
    cases a : s k <;> cases b : t k <;> simp_all

theorem map_eq {n : α → Option β} {ys : List (α × β)}
    (h : represents m xs) (g : represents n ys) :
    m = n ↔ (xs.length = ys.length ∧ ∀ p ∈ xs, p ∈ ys) := by
  constructor
  · rintro rfl
    have size := (length h).symm.trans (length g)
    exact ⟨by omega, fun ⟨k, v⟩ mem => (g.2 k v).mp ((h.2 k v).mpr mem)⟩
  · rintro ⟨size, sub⟩
    have nd : xs.Nodup := (List.pairwise_map.mp h.1).imp fun diff eq => diff (congrArg Prod.fst eq)
    funext k
    have same (v : β) : m k = some v ↔ n k = some v :=
      (h.2 k v).trans ((same_entries nd size sub (k, v)).trans (g.2 k v).symm)
    cases a : m k with
    | some v => exact ((same v).mp a).symm
    | none =>
      cases b : n k with
      | none => rfl
      | some v => exact a.symm.trans ((same v).mpr b)

/-- A stale value surviving an overwrite invalidates the guarded check. -/
theorem stale :
    ¬ represents (Map.insert (Map.insert Map.empty 1 2) 1 3 : Nat → Option Nat) [(1, 2)] := by
  intro h
  have eq := (h.2 1 2).mpr (by simp)
  simp [Map.get, Map.insert] at eq

/-- Even a singleton support cannot be discarded when checking a universal. -/
theorem missing :
    ¬ (∀ k, Set.contains (Set.insert Set.empty (1 : Nat)) k = true → k = 0) := by
  intro h
  have bad := h 1 (by simp [Set.contains, Set.insert])
  contradiction

end NativeProof.FiniteCollections
