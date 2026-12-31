import HostLockEffect

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

def credit (s : Pool V) (i : Nat) := if i = s.current.id then s.locks.length else 0

theorem switching (live : (switchOut c s).stop = .live) :
    s.stop = .live ∧ s.locks = [] := by
  have denied := mt (switchInvalid (s := s) (c := c)).mpr (by simp [live])
  have active : s.stop = .live := by
    unfold switchOut at live
    split at live <;> assumption
  simp [active] at denied
  exact ⟨active,denied⟩

variable [DecidableEq V]

theorem switchDepth {n : Nat} (ok : Good s) (active : s.stop = .live)
    (size : n ≤ s.locks.length)
    (step : Depth n op e) (changed : e.status = .switched)
    (live : (transit c s a op e.status e.mark).stop = .live) :
    pending e.state = 0 := by
  simp only [Depth,changed] at step
  rw [changed] at live
  cases h : e.mark <;> rw [h] at live step
  case ret =>
    have single : s.locks.length = 1 := by
      apply Classical.byContradiction
      intro many
      have bad := (unlockInvalid (c := c) ok active a.value).mpr many
      change (switchOut c (unlock s a.value)).stop = .live at live
      rw [live] at bad
      contradiction
    simp at step
    omega
  case wait =>
    have empty := (switching (c := c) (s := s) live).2
    simp [empty] at size
    simpa [size] using step
  all_goals
    have pass := switching (c := c) (s := effect c s a op) live
    have eq := (effectKeeps pass.1).2
    rw [pass.2,List.length_nil] at eq
    simp at step
    omega

#print axioms switching
#print axioms switchDepth
end Makoto.S1.Cooperative.Network.Registry.LockStack
