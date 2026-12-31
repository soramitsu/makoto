import HostScheduleSource

/-! Terminal predictions from a matched live prefix. A worker
    return does not count as a successful entry return. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
variable {t : Table C V} {op : Op} {e : Raw.Event C} {s : Pool V}

variable [DecidableEq V]

theorem adviceStep (same : Matches x t) (atStack : x.stack x.pool.current.id = some y)
    (a : Answer V) :
    Tasks.Step (model cur p b) (.running t)
      (.running (told t x.pool.current.id y (request x.pool a))) :=
  supply (cur := cur) (p := p) (b := b) _ _ _ (visible same atStack) rfl

theorem returned (same : Matches x t) (atStack : x.stack x.pool.current.id = some y)
    (entry : x.pool.current.id = Tasks.mainId)
    (done : (event cur p b x.pool a y).status = .returned) :
    Tasks.Reachable (model cur p b) (.running t) (.exit (.inr a.value)) := by
  refine .step (.step .refl (adviceStep same atStack a)) (.schedule (engaged _ _ _) ?_)
  rw [decoded]
  simp only [enact,done]
  exact .exit entry

theorem aborted (same : Matches x t) (atStack : x.stack x.pool.current.id = some y)
    {why : Raw.Trap} (bad : (event cur p b x.pool a y).status = .abort why) :
    Tasks.Reachable (model cur p b) (.running t) (.fault why) := by
  refine .step (.step .refl (adviceStep same atStack a)) (.schedule (engaged _ _ _) ?_)
  rw [decoded]
  simp only [enact,bad]
  exact .fault

def Outcome (m : Model C V) (t : Table C V) (x : System C V) :=
  match x.pool.stop with
  | .live => ∃ u, Tasks.Reachable m (.running t) (.running u) ∧ Matches x u
  | .returned v => Tasks.Reachable m (.running t) (.exit (.inr v))
  | .fault why => Tasks.Reachable m (.running t) (.fault why)
  | .invalid | .deadlock => False

theorem prefixPath {m : Model C V} {u : Table C V} {z}
    (first : Tasks.Reachable m (.running t) (.running u))
    (rest : Tasks.Reachable m (.running u) z) :
    Tasks.Reachable m (.running t) z := by
  induction rest with
  | refl => exact first
  | step _ move ih => exact .step ih move

theorem prepend {m : Model C V} {u : Table C V}
    (start : Tasks.Reachable m (.running t) (.running u)) (out : Outcome m u x) :
    Outcome m t x := by
  unfold Outcome at *
  cases h : x.pool.stop <;> rw [h] at out <;> try contradiction
  · obtain ⟨v,path,matchEnd⟩ := out
    exact ⟨v,prefixPath start path,matchEnd⟩
  · exact prefixPath start out
  · exact prefixPath start out

#print axioms adviceStep
#print axioms returned
#print axioms aborted
#print axioms prepend
end Makoto.S1.Cooperative.Network.Registry.Simulation
