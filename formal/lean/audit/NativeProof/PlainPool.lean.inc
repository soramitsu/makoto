import PlainMove
import PlainLayout

/-!
The payload heap contains exactly the buffers still owned by the
direct table. A call installs only newly supplied arguments, and only
at vacant addresses. Its remaining payloads must be the result of
running the projected drops on this very heap.
-/
namespace NativeProof.PlainPool
open PayloadC (Raw)
open PayloadPool (names Owns drain)
open PlainEdit (translate ValidImage)
open PlainLayout (base heap Resident)
open GrowHeap (Heap)
open Arena (State Good)

def addresses (s : State) (ds : List Raw) := names (ds.map (translate (base s)))

def Exact (s : State) (bank pool : Heap) (ds : List Raw) :=
  ∀ p, pool p = if p ∈ addresses s ds then heap s bank p else none

def add (s : State) (bank pool : Heap) (ds : List Raw) : Option Heap :=
  if ∀ p ∈ addresses s ds, pool p = none then
    some (fun p => if p ∈ addresses s ds then heap s bank p else pool p)
  else none

variable {s : State} {bank pool backing after : Heap}
  {ds incoming releases survivors : List Raw}

theorem address_append (s : State) (a b : List Raw) :
    addresses s (a ++ b) = addresses s a ++ addresses s b := by
  rw [addresses, List.map_append, names, List.filterMap_append]
  rfl

theorem added (current : Exact s bank pool ds)
    (once : (addresses s (ds ++ incoming)).Nodup) :
    ∃ loaded, add s bank pool incoming = some loaded ∧ Exact s bank loaded (ds ++ incoming) := by
  rw [address_append] at once
  have vacant : ∀ p ∈ addresses s incoming, pool p = none := by
    intro p hit
    have miss : p ∉ addresses s ds :=
      fun clash => (List.nodup_append.mp once).2.2 p clash p hit rfl
    rw [current p, if_neg miss]
  rw [add, if_pos vacant]
  refine ⟨_, rfl, ?_⟩
  intro p
  by_cases new : p ∈ addresses s incoming <;> simp [new, address_append, current p]

theorem represented (ok : Good s) (owns : Owns bank backing ds)
    (here : ∀ p ∈ names ds, Resident s bank p) (current : Exact s bank pool ds) :
    ValidImage bank pool (base s) ds ∧
      Owns pool pool (ds.map (translate (base s))) := by
  obtain ⟨valid, distinct⟩ := PlainLayout.arguments ok owns here
  have image : ValidImage bank pool (base s) ds := by
    intro d mem v stored
    refine PayloadC.frame (valid _ mem _ stored) ?_
    intro p hit
    have active : p ∈ addresses s ds :=
      List.mem_filterMap.mpr ⟨_, List.mem_map_of_mem mem, hit⟩
    rw [current, if_pos active]
  refine ⟨image, distinct, ?_, fun _ _ => rfl⟩
  intro d hit
  obtain ⟨raw, live, rfl⟩ := List.mem_map.mp hit
  obtain ⟨v, encoded⟩ := owns.stored _ live
  exact ⟨v, image _ live _ encoded⟩

theorem consumed (current : Exact s bank pool ds)
    (owns : Owns pool pool (ds.map (translate (base s))))
    (balance : ds.Perm (releases ++ survivors))
    (done : drain pool (releases.map (translate (base s))) = some after) :
    Exact s bank after survivors := by
  have moved := balance.map (translate (base s))
  rw [List.map_append] at moved
  have disjoint := PayloadPool.permute owns moved
  obtain ⟨last, ran, _, effect⟩ := PayloadPool.consume disjoint
  cases Option.some.inj (ran.symm.trans done)
  have same : (addresses s ds).Perm (addresses s releases ++ addresses s survivors) := by
    rw [← address_append]
    exact (balance.map _).filterMap _
  have once := same.nodup owns.distinct
  intro p
  rw [effect, current]
  change (if p ∈ addresses s releases then none else if p ∈ addresses s ds then heap s bank p else none) = _
  by_cases hit : p ∈ addresses s survivors
  · have keep : p ∉ addresses s releases :=
      fun clash => (List.nodup_append.mp once).2.2 p clash p hit rfl
    have active := same.mem_iff.mpr (List.mem_append_right _ hit)
    rw [if_neg keep, if_pos active, if_pos hit]
  · rw [if_neg hit]
    by_cases released : p ∈ addresses s releases
    · rw [if_pos released]
    · have absent : p ∉ addresses s ds := fun mem =>
        (not_or.mpr ⟨released, hit⟩) (List.mem_append.mp (same.mem_iff.mp mem))
      rw [if_neg released, if_neg absent]

run_cmd do
  checkNativeProofAxioms ``address_append
  checkNativeProofAxioms ``added
  checkNativeProofAxioms ``represented
  checkNativeProofAxioms ``consumed

end NativeProof.PlainPool
