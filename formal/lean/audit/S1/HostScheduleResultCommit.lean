import HostScheduleResultTable

/-! Transport saved results through both simulated steps. Registry bounds
    prevent a fresh spawn or the running task from overwriting a saved slot. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable [DecidableEq V] {m : Model C V} {reply : Signal V}

local notation "mid" => told t x.pool.current.id y reply

theorem before (same : Accurate x t) (ok : Backed x)
    (move : Tasks.Fire m mid x.pool.current.id 0 (enact cur p op a.value e) (.running u)) :
    Held (Recorded u) x.pool := by
  intro task mem v done
  obtain ⟨_,absent,_,_,_,old⟩ := head.mp ok
  have away : task.status.id ≠ x.pool.current.id := by
    intro eq
    exact absent (List.mem_map.mpr ⟨task,mem,eq⟩)
  have bound : task.status.id < (mid).tasks.next := by
    change task.status.id < t.tasks.next
    rw [same.1.1]
    exact (old.2 task mem).2.1
  unfold Recorded
  rw [priorSlot move away bound]
  simp only [told,Tasks.Pool.resume,Tasks.Table.put,if_neg away]
  exact same.2 task mem v done

theorem after (same : Accurate x t) (ok : Backed x)
    (move : Tasks.Fire m mid x.pool.current.id 0 (enact cur p op a.value e) (.running u))
    (matched : Matches (commit cur p c x a op e) u) :
    Accurate (commit cur p c x a op e) u := by
  let base := {x.pool with spent := e.state.ticks}
  have kept : Held (Recorded u) base := before same ok move
  exact ⟨matched,transitResult (s := base) (c := c) (a := a) (op := op) kept
    (P := fun i => (x.stack i).isSome) ok e.status e.mark (returnedValue move)⟩

#print axioms before
#print axioms after
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
