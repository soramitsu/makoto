import PayloadInput

/-!
One live allocation per nonempty owner, counting spare capacity even
for a zero-length vector. Only still-owned descriptors may be read
through the current pool. The initial heap is used as a proof index.
-/
namespace NativeProof.PayloadPool
open GrowHeap (Heap put)
open PayloadC (Raw owner)
open TableABI (Stored)

def names (ds : List Raw) := ds.filterMap owner

structure Owns (bank pool : Heap) (ds : List Raw) : Prop where
  distinct : (names ds).Nodup
  stored : ∀ d ∈ ds, ∃ v, Stored bank v d
  active : ∀ p ∈ names ds, pool p = bank p

def drain (pool : Heap) : List Raw → Option Heap
  | [] => some pool
  | d :: ds => (PayloadC.drop pool d).bind (fun next => drain next ds)

variable {bank pool : Heap} {ds rest : List Raw}

theorem permute (ok : Owns bank pool ds) (eq : ds.Perm rest) : Owns bank pool rest := by
  have same := eq.filterMap owner
  exact ⟨same.nodup ok.distinct, fun d mem => ok.stored d (eq.mem_iff.mpr mem),
    fun p mem => ok.active p (same.mem_iff.mpr mem)⟩

theorem current (ok : Owns bank pool ds) {d : Raw} (mem : d ∈ ds) {v : GetAllocation.Bytes}
    (stored : Stored bank v d) : Stored pool v d :=
  PayloadC.frame stored (fun p hit => ok.active p (List.mem_filterMap.mpr ⟨d, mem, hit⟩))

theorem drain_append (pool : Heap) (a b : List Raw) :
    drain pool (a ++ b) = (drain pool a).bind (fun next => drain next b) := by
  induction a generalizing pool with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, drain, ih, Option.bind_assoc]

-- Discharge each release in order and keep the remaining owners valid.
theorem consume (ok : Owns bank pool (ds ++ rest)) :
    ∃ last, drain pool ds = some last ∧ Owns bank last rest ∧
      ∀ p, last p = if p ∈ names ds then none else pool p := by
  induction ds generalizing pool with
  | nil => exact ⟨pool, rfl, ok, by simp [names]⟩
  | cons d ds ih =>
    rw [List.cons_append] at ok
    obtain ⟨v, vd⟩ := ok.stored _ (List.mem_cons_self ..)
    have release := PayloadC.dropped (current ok (List.mem_cons_self ..) vd)
    have stored := fun a ha => ok.stored a (List.mem_cons_of_mem d ha)
    cases id : owner d with
    | none =>
      have nodup := ok.distinct
      simp only [names, List.filterMap_cons, id] at nodup
      have tail : Owns bank pool (ds ++ rest) :=
        ⟨nodup, stored, fun p hp => ok.active p (by simpa only [names, List.filterMap_cons, id] using hp)⟩
      obtain ⟨last, done, live, gone⟩ := ih tail
      exact ⟨last, by simp [drain, release, id, done], live,
        by simpa only [names, List.filterMap_cons, id] using gone⟩
    | some q =>
      have nodup := ok.distinct
      simp only [names, List.filterMap_cons, id, List.nodup_cons] at nodup
      have tail : Owns bank (put pool q none) (ds ++ rest) := by
        refine ⟨nodup.2, stored, ?_⟩
        intro p hp
        have neq : p ≠ q := by rintro rfl; exact nodup.1 hp
        rw [put, if_neg neq]
        exact ok.active p (by simp only [names, List.filterMap_cons, id]; exact List.mem_cons_of_mem _ hp)
      obtain ⟨last, done, live, gone⟩ := ih tail
      refine ⟨last, by simp [drain, release, id, done], live, ?_⟩
      intro p
      rw [gone]
      by_cases e : p = q <;> simp [names, id, put, e]

theorem finish (ok : Owns bank pool ds) :
    drain pool ds = some (fun p => if p ∈ names ds then none else pool p) := by
  have all : Owns bank pool (ds ++ []) := by simpa
  obtain ⟨last, done, _, eq⟩ := consume all
  rw [done, funext eq]

run_cmd do
  checkNativeProofAxioms ``permute
  checkNativeProofAxioms ``current
  checkNativeProofAxioms ``drain_append
  checkNativeProofAxioms ``consume
  checkNativeProofAxioms ``finish

end NativeProof.PayloadPool
