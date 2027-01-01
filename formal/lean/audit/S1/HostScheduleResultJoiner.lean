import HostScheduleResultWake

/-! For a suspended join, finish sends the actual result to the selected
    waiter. Its wake slot and the delivery log distinguish the two outcomes. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

def offering (j : Thread Unit V) (v : V) : Thread Unit V := {j with status := j.status.woken v}

theorem place {j : Thread Unit V} {v : V} (listed : (ids s.rest).Nodup)
    (clear : s.locks = []) (mem : j ∈ s.rest) (ready : ReadyValue j v) :
    (Received (schedule c s) j v ∧ (schedule c s).log = (j.status.id,.data v) :: s.log) ∨
      Awaiting (schedule c s) j := by
  obtain ⟨picked,found,fast⟩ := nextReady mem ready
  by_cases eq : picked.task.status.id = j.status.id
  · cases uniqueId listed (Cooperative.selected _ _ _ found).1 mem eq
    exact .inl (receive clear found fast ready)
  exact .inr (keep clear found fast mem eq)

def waitingFor (s : Pool V) :=
  s.rest.find? fun t => t.status.wait == .join s.current.id

theorem blockedJoin {j : Thread Unit V} (valid : Valid P s) (worker : s.current.id ≠ 1)
    (clear : s.locks = []) (found : waitingFor s = some j)
    (openTask : j.status.result = none) (v : V) :
    j.status.wait = .join s.current.id ∧ j.status.id ≠ s.current.id ∧
    ((Received (finish c s v) (offering j v) v ∧
      (finish c s v).log = (j.status.id,.data v) :: s.log) ∨
      Awaiting (finish c s v) (offering j v)) := by
  unfold waitingFor at found
  have owns := List.mem_of_find?_eq_some found
  have wants := List.find?_some found
  have other : j.status.id ≠ s.current.id := by
    intro eq
    exact (head.mp valid).2.1 (List.mem_map.mpr ⟨j,owns,eq⟩)
  refine ⟨?_,other,?_⟩
  · simpa using wants
  let f := fun (m : Meta V) => m.woken v
  have present : offering j v ∈ (replace s j.status.id f).rest := by
    exact List.mem_map.mpr ⟨j,owns,by simp [offering,f]⟩
  have updated := update valid j.status.id f (fun _ => ⟨rfl,rfl⟩)
  have live : ReadyValue (offering j v) v := ⟨openTask,rfl,rfl⟩
  have out := place (c := c) (head.mp updated).2.2.2.2.2.1 clear present live
  simpa only [finish,if_neg worker,found] using out

#print axioms place
#print axioms blockedJoin
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
