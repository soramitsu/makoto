import HostReapShape

/-! Clearing an absent result preserves every live and held slot. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable {i : Nat} {v : V}

theorem listed (ok : Valid P s) {q : Thread Unit V} (mem : q ∈ s.rest)
    (done : q.status.result = some v) : valueAt s q.status.id = some v := by
  unfold valueAt
  cases find : s.rest.find? (fun t => t.status.id == q.status.id) with
  | none =>
    have impossible := List.find?_eq_none.mp find q mem
    simp at impossible
  | some t =>
    have hit := List.find?_some find
    have eq : t.status.id = q.status.id := beq_iff_eq.mp hit
    cases uniqueId (head.mp ok).2.2.2.2.2.1 (List.mem_of_find?_eq_some find) mem eq
    exact done

theorem erasedMatch (matchNow : Accurate x t) (ok : Backed x)
    (done : Recorded t i v) (gone : valueAt x.pool i = none) :
    Accurate x (erase t i) := by
  refine ⟨⟨matchNow.1.1,?_⟩,?_⟩
  · intro k
    have same := matchNow.1.2 k
    by_cases id : k = i
    · subst k
      unfold Recorded at done
      rw [done] at same
      simpa only [erase,Tasks.Table.put,if_pos rfl,view] using same
    simpa only [erase,Tasks.Table.put,if_neg id] using same
  intro q mem w result
  have bound := listed ok mem result
  have ne : q.status.id ≠ i := by
    intro eq
    rw [eq,gone] at bound
    cases bound
  simpa only [Recorded,erase,Tasks.Table.put,if_neg ne] using matchNow.2 q mem w result

def Tidy (x : System C V) (t : Table C V) (n : Nat) :=
  ∀ i, n ≤ i → ∀ v, Recorded t i v → valueAt x.pool i = some v

theorem allHigh (ok : Sized t) : Tidy x t t.tasks.next := by
  intro j high w result
  exact (Nat.not_lt_of_ge high (ok.2 _ _ result).1.2).elim

theorem lower (ok : Tidy x t (i+1)) (same : Accurate x t)
    (clear : ∀ v, Recorded t i v → valueAt x.pool i ≠ none) : Tidy x t i := by
  intro j high w result
  by_cases eq : j = i
  · subst j
    cases value : valueAt x.pool i with
    | none => exact (clear w result value).elim
    | some z =>
      have recorded := (delivers same.2 i z value).1
      unfold Recorded at recorded result
      rw [result] at recorded
      cases recorded
      rfl
  exact ok j (by omega) w result

theorem lowerErased (ok : Tidy x t (i+1)) : Tidy x (erase t i) i := by
  intro j high w result
  by_cases eq : j = i
  · simp [Recorded,erase,Tasks.Table.put,eq] at result
  apply ok j (by omega)
  simpa only [Recorded,erase,Tasks.Table.put,if_neg eq] using result

#print axioms listed
#print axioms erasedMatch
#print axioms allHigh
#print axioms lower
#print axioms lowerErased
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
