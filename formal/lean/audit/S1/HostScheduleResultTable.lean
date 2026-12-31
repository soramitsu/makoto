import HostScheduleResultEffects

/-! At a return the task machine records the actual worker ID and payload.
    Only the acting task and a newly issued slot may change. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

def Recorded (t : Table C V) (i : Nat) (v : V) :=
  t.tasks.read i = some (.done 0 (.inr v))

def Accurate (x : System C V) (t : Table C V) :=
  Matches x t ∧ Held (Recorded t) x.pool

variable [DecidableEq V] {m : Model C V} {v : V} {i j : Nat}

theorem retains (move : Tasks.Fire m t i 0 (resumeOrSpawn cur p op y) (.running u))
    (other : j ≠ i) (old : j < t.tasks.next) : u.tasks.read j = t.tasks.read j := by
  have prior := Nat.ne_of_lt old
  cases op with
  | spawn fid =>
    simp only [resumeOrSpawn] at move
    split at move
    · cases move
    cases move <;> simp [Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,other,prior]
  | _ =>
    simp only [resumeOrSpawn] at move
    cases move
    simp [Tasks.Pool.resume,Tasks.Table.put,other]

theorem priorSlot (move : Tasks.Fire m t i 0 (enact cur p op v e) (.running u))
    (other : j ≠ i) (old : j < t.tasks.next) : u.tasks.read j = t.tasks.read j := by
  by_cases alive : e.status = .running ∨ e.status = .switched
  · rw [advances alive] at move
    exact retains move other old
  cases status : e.status with
  | returned =>
    simp only [enact,status] at move
    cases move
    simp [Tasks.Table.put,other]
  | abort =>
    simp only [enact,status] at move
    cases move
  | _ => simp [status] at alive

theorem returnedValue (move : Tasks.Fire m t i 0 (enact cur p op v e) (.running u))
    (done : e.status = .returned) : Recorded u i v := by
  simp only [enact,done] at move
  cases move
  simp [Recorded,Tasks.Table.put]

#print axioms retains
#print axioms priorSlot
#print axioms returnedValue
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
