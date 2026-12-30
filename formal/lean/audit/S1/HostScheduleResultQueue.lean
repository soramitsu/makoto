import HostScheduleReplay

/-! A pending result keeps its task ID and value through scheduling, wakeup,
    joining and detaching. Only a worker return can introduce a new value. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

def Held (R : Nat → V → Prop) (s : Pool V) :=
  ∀ t ∈ s.rest, ∀ v, t.status.result = some v → R t.status.id v

theorem scheduled (stored : Held R s) : Held R (schedule c s) := by
  unfold schedule
  split
  · exact stored
  split
  · exact stored
  rename_i q _
  intro task mem
  have rest : task ∈ parked s.rest q := by
    have log (u : Pool V) (w : Option V) : (record u w).rest = u.rest := by cases w <;> rfl
    simp only [log] at mem
    exact mem
  exact stored task (List.mem_filter.mp rest).1

theorem inserted (stored : Held R s) (m : Meta V) (ok : ∀ v, m.result = some v → R m.id v) :
    Held R (save s m) := by
  intro task mem
  rcases List.mem_cons.mp ((saved s m).mem_iff.mp mem) with rfl | old
  · exact ok
  exact stored task old

theorem updated (stored : Held R s) (i : Nat) (f : Meta V → Meta V)
    (same : ∀ m, (f m).id = m.id ∧ (f m).result = m.result) :
    Held R (replace s i f) := by
  intro task mem v done
  obtain ⟨old,member,rfl⟩ := List.mem_map.mp mem
  by_cases hit : old.status.id = i
  · simp only [hit,if_true,(same old.status).2] at done
    simp only [hit,if_true,(same old.status).1]
    exact hit ▸ stored old member v done
  simp only [if_neg hit] at done ⊢
  exact stored old member v done

theorem completed (stored : Held R s) (v : V) (produced : R s.current.id v) :
    Held R (finish c s v) := by
  unfold finish
  split
  · intro task mem
    contradiction
  apply scheduled
  split
  · exact updated stored _ _ (fun _ => ⟨rfl,rfl⟩)
  split
  · exact stored
  apply inserted stored
  intro z same
  cases Option.some.inj same
  exact produced

theorem joinOrDrop (stored : Held R s) (id : Nat) (join : Bool) :
    Held R (joinOrDetach s id join) := by
  unfold joinOrDetach
  split
  · exact stored
  split
  · exact fun _ h => stored _ (List.mem_filter.mp h).1
  split
  · exact stored
  exact updated stored id (fun m => {m with detached := true}) (fun _ => ⟨rfl,rfl⟩)

#print axioms scheduled
#print axioms inserted
#print axioms updated
#print axioms completed
#print axioms joinOrDrop
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
