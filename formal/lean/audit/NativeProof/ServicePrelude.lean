import Makoto.V2
import audit.NativeProof.ContiguousSplice

/-! Agreement of the rules-2 helpers with the arithmetic preparation
model and the finite-map and finite-set laws of A1 §11. -/

namespace NativeProof.ServicePrelude
open Makoto.V2
open scoped Classical

variable {α β : Type}

theorem slice (xs : List α) (lo hi : Int) :
    list_slice xs lo hi = GuardedSplice.list_slice xs lo hi := rfl

theorem splice (xs ys : List α) (lo hi : Int) :
    list_splice xs lo hi ys = GuardedSplice.splice xs lo hi ys := rfl

theorem set_nonnegative (xs : List α) (i : Int) (x : α) (lo : 0 ≤ i) :
    list_set xs i x = xs.set i.toNat x := by simp [list_set,Makoto.Seq.update,lo]

theorem set_outside (xs : List α) (i : Int) (x : α)
    (outside : i < 0 ∨ Makoto.Seq.len xs ≤ i) :
    list_set xs i x = xs := by
  unfold list_set Makoto.Seq.update
  split
  · unfold Makoto.Seq.len at outside
    exact List.set_eq_of_length_le (by omega)
  · rfl

private theorem deduplicate (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ ys := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,nd,mem⟩ := ih
    by_cases ha : a ∈ ys
    · refine ⟨ys,nd,fun x => ?_⟩
      simp only [List.mem_cons,mem]
      exact ⟨fun h => h.elim (fun e => e.symm ▸ ha) id, Or.inr⟩
    · exact ⟨a :: ys, List.nodup_cons.mpr ⟨ha,nd⟩, by simp [mem]⟩

theorem finite_listing {s : α → Bool} (h : Set.finite s) :
    ∃ xs, Set.listing s xs := by
  obtain ⟨xs,mem⟩ := h
  obtain ⟨ys,nd,same⟩ := deduplicate xs
  exact ⟨ys,nd,fun x => (mem x).trans (same x)⟩

theorem size_le {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have h : a ∈ ys := sub (by simp)
    have le := ih (ys := ys.erase a) tail (by
      intro x hx
      have different : x ≠ a := by intro eq; subst x; exact absent hx
      exact (List.mem_erase_of_ne different).mpr (sub (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem h] at le
    have pos := List.length_pos_of_mem h
    simp only [List.length_cons]
    omega

/-- Cardinality does not depend on a particular enumeration. -/
theorem listed_length {s : α → Bool} {xs : List α} (h : Set.listing s xs) :
    Set.len s = (xs.length : Int) := by
  have existsList : ∃ ys, Set.listing s ys := ⟨xs,h⟩
  rw [Set.len, dif_pos existsList]
  have other := Classical.choose_spec existsList
  have left := size_le other.1 (ys := xs) (fun {x} hx => (h.2 x).mp ((other.2 x).mpr hx))
  have right := size_le h.1 (ys := Classical.choose existsList)
    (fun {x} hx => (other.2 x).mp ((h.2 x).mpr hx))
  rw [Nat.le_antisymm left right]

theorem insert_finite {s : α → Bool} (h : Set.finite s) (key : α) :
    Set.finite (Set.insert s key) := by
  obtain ⟨xs,mem⟩ := h
  refine ⟨key :: xs,fun x => ?_⟩
  by_cases same : x = key <;> simp [Set.insert,same,mem]

theorem remove_finite {s : α → Bool} (h : Set.finite s) (key : α) :
    Set.finite (Set.remove s key) := by
  obtain ⟨xs,mem⟩ := h
  refine ⟨xs.filter (fun x => decide (x ≠ key)),fun x => ?_⟩
  by_cases same : x = key <;> simp [Set.remove,same,mem]

theorem empty_length : Set.len (@Set.empty α) = 0 :=
  listed_length (xs := []) (by simp [Set.listing,Set.empty])

theorem empty_finite : Set.finite (@Set.empty α) :=
  ⟨[], by simp [Set.empty]⟩

theorem insert_length {s : α → Bool} (h : Set.finite s) (k : α) :
    Set.len (Set.insert s k) = Set.len s + (if s k then 0 else 1) := by
  obtain ⟨xs,listing⟩ := finite_listing h
  by_cases hit : s k = true
  · have same : Set.insert s k = s := by
      funext j
      by_cases eq : j = k <;> simp [Set.insert,eq,hit]
    simp [same,hit]
  · have fresh : k ∉ xs := fun hk => hit ((listing.2 k).mpr hk)
    have added : Set.listing (Set.insert s k) (k :: xs) := by
      refine ⟨List.nodup_cons.mpr ⟨fresh,listing.1⟩,fun j => ?_⟩
      by_cases eq : j = k <;> simp [Set.insert,eq,listing.2]
    rw [listed_length added,listed_length listing]
    simp [hit]

theorem remove_length {s : α → Bool} (h : Set.finite s) (k : α) :
    Set.len (Set.remove s k) = Set.len s - (if s k then 1 else 0) := by
  obtain ⟨xs,listing⟩ := finite_listing h
  by_cases hit : s k = true
  · have mem := (listing.2 k).mp hit
    have smaller : Set.listing (Set.remove s k) (xs.erase k) := by
      refine ⟨List.Nodup.erase k listing.1,fun j => ?_⟩
      rw [listing.1.mem_erase_iff]
      by_cases eq : j = k <;> simp [Set.remove,eq,listing.2]
    rw [listed_length smaller,listed_length listing,List.length_erase_of_mem mem,if_pos hit]
    have pos := List.length_pos_of_mem mem
    omega
  · have same : Set.remove s k = s := by
      funext j
      by_cases eq : j = k <;> simp [Set.remove,eq,hit]
    simp [same,hit]

theorem insert_domain (m : α → Option β) (k : α) (v : β) :
    Map.dom (Map.insert m k v) = Set.insert (Map.dom m) k := by
  funext j
  by_cases same : j = k <;> simp [Map.dom,Map.contains,Map.insert,Set.insert,same]

theorem remove_domain (m : α → Option β) (k : α) :
    Map.dom (Map.remove m k) = Set.remove (Map.dom m) k := by
  funext j
  by_cases same : j = k <;> simp [Map.dom,Map.contains,Map.remove,Set.remove,same]

theorem empty_domain : Map.dom (@Map.empty α β) = Set.empty := rfl

theorem map_insert_length {m : α → Option β} (h : Set.finite (Map.dom m)) (k : α) (v : β) :
    Map.len (Map.insert m k v) = Map.len m + (if Map.contains m k then 0 else 1) := by
  rw [Map.len, insert_domain]
  exact insert_length h k

theorem map_remove_length {m : α → Option β} (h : Set.finite (Map.dom m)) (k : α) :
    Map.len (Map.remove m k) = Map.len m - (if Map.contains m k then 1 else 0) := by
  rw [Map.len, remove_domain]
  exact remove_length h k

theorem replace (m : α → Option β) (k : α) (v w : β) :
    Map.insert (Map.insert m k v) k w = Map.insert m k w := by
  funext j
  by_cases same : j = k <;> simp [Map.insert,same]

theorem lookup_insert (m : α → Option β) (k j : α) (v : β) :
    Map.get (Map.insert m k v) j = if j = k then some v else Map.get m j := rfl

theorem lookup_remove (m : α → Option β) (k j : α) :
    Map.get (Map.remove m k) j = if j = k then none else Map.get m j := rfl

end NativeProof.ServicePrelude
