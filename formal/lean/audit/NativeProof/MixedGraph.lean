import audit.NativeProof.StructuralIntern
import audit.NativeProof.BinderTrace

namespace NativeProof.MixedGraph
open ScalarNodes ScalarConstruction StructuralIntern

def Retains (g out : Graph A) := ∀ (i : Nat) (n : Node A), g[i]? = some n → out[i]? = some n

theorem Retains.trans {g mid out : Graph A} (first : Retains g mid) (rest : Retains mid out) :
    Retains g out := fun i n h => rest i n (first i n h)

theorem Retains.range {g out : Graph A} (keep : Retains g out) (i : Nat) (inside : i < g.length) :
    i < out.length :=
  (List.getElem?_eq_some_iff.mp (keep i g[i] (List.getElem?_eq_getElem inside))).choose

theorem Retains.truth {g out : Graph A} (keep : Retains g out)
    (h : valid atom m out) : valid atom m g := fun i n found => h i n (keep i n found)

theorem children (a : A → Bool) (m m' : Nat → Bool) (n : Node A)
    (h : ∀ i ∈ refs n, m i = m' i) : meaning a m n = meaning a m' n := by
  cases n <;> simp_all [meaning,refs]

/-- Values outside the stored graph are immaterial. Every assignment of the
atoms determines exactly one value at each stored ID. -/
theorem unique_values {g : Graph A} (back : Backward g) (a : A → Bool) (m m' : Nat → Bool)
    (left : valid a m g) (right : valid a m' g) (i : Nat) (inside : i < g.length) : m i = m' i := by
  induction i using Nat.strongRecOn with
  | ind i earlier =>
    let node := g[i]
    have found : g[i]? = some node := List.getElem?_eq_getElem inside
    rw [left i node found,right i node found]
    exact children a m m' node (fun j hj => earlier j (back i node found j hj)
      (Nat.lt_trans (back i node found j hj) inside))

def mask (g : Graph A) (m : Nat → Bool) (i : Nat) := if i < g.length then m i else false

theorem masked_good {g : Graph A} (back : Backward g) (a : A → Bool) (m : Nat → Bool)
    (h : valid a m g) : Good a (mask g m) g := by
  constructor
  · intro i node hi
    have inside := (List.getElem?_eq_some_iff.mp hi).choose
    rw [mask,if_pos inside,h i node hi]
    apply children
    intro j hj
    simp [mask,Nat.lt_trans (back i node hi j hj) inside]
  · intro i n found j hj
    exact Nat.lt_trans (back i n found j hj) (List.getElem?_eq_some_iff.mp found).choose
  · intro i outside
    simp [mask,Nat.not_lt.mpr outside]

theorem project_valid {g : Graph A} (f : A → B) (a : B → Bool)
    (h : valid (a ∘ f) m g) : valid a m (StructuralProjection.graphMap f g) := by
  intro i n hn
  simp only [StructuralProjection.graphMap,List.getElem?_map,Option.map_eq_some_iff] at hn
  obtain ⟨node,found,rfl⟩ := hn
  have v := h i node found
  cases node <;> exact v

/-- Use the final graph valuation directly, also for operands interned by a
previous visit. Its values at newly appended IDs outside the prefix need
not be false. -/
theorem insert_value [DecidableEq A] (s : Arena A) (wf : WellFormed s) (q : Node A)
    (ready : InRange s.nodes q) (a : A → Bool) (m : Nat → Bool)
    (h : valid a m (insert s q).1.nodes) :
    (insert s q).2 < (insert s q).1.nodes.length ∧ m (insert s q).2 = meaning a m q := by
  have ⟨_,well,keep,_⟩ := insert_add s wf q ready
  have initialGood := masked_good wf.backwards a m ((Retains.truth keep) h)
  obtain ⟨next,gn,_,bound,atRoot⟩ := insert_meaning s wf q ready a (mask s.nodes m) initialGood
  refine ⟨bound, (unique_values well.backwards a m next h gn.values _ bound).trans (atRoot.trans ?_)⟩
  exact children a _ _ q (fun j hj => by simp [mask,ready j hj])

end NativeProof.MixedGraph
