import HostLockSwitching
import HostLockDepth

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

def Fits (x : System C V) :=
  ∀ i q, x.stack i = some q → pending q ≤ credit x.pool i

theorem freshFits (cur : Raw.Cursor C) (p : Program) (fid : Nat) (seed : Seed) :
    Fits (initial cur p fid seed : System C V) := by
  intro i q hit
  simp only [initial] at hit
  split at hit
  · rw [startsEmpty hit]; exact Nat.zero_le _
  · contradiction

variable [DecidableEq V]

theorem stepCredit (ok : Good s) (active : s.stop = .live) {n : Nat}
    (size : n ≤ s.locks.length) (step : Depth n op e)
    (live : (transit c s a op e.status e.mark).stop = .live) (keep : e.status ≠ .returned) :
    pending e.state ≤ credit (transit c s a op e.status e.mark) s.current.id := by
  cases status : e.status with
  | returned => contradiction
  | abort why => simp [status,transit] at live
  | running =>
    rw [status] at live
    have hold := effectKeeps (c := c) (s := s) (a := a) (op := op) live
    simp only [Depth,status] at step
    simp only [credit,transit,hold.1,hold.2,↓reduceIte]
    omega
  | switched =>
    rw [switchDepth ok active size step status live]
    exact Nat.zero_le _

theorem commitFits (good : Good x.pool) (active : x.pool.stop = .live)
    (fits : Fits x) (hit : x.stack x.pool.current.id = some cfg)
    (step : Depth (pending cfg) op e)
    (live : (commit cur p c x a op e).pool.stop = .live) :
    Fits (commit cur p c x a op e) := by
  intro i q found
  simp only [commit,stacks] at found
  have prev (h : i ≠ x.pool.current.id) (has : x.stack i = some q) :
      pending q ≤ credit (commit cur p c x a op e).pool i := by
    have small := fits i q has
    rw [credit,if_neg h] at small
    exact Nat.le_trans small (Nat.zero_le _)
  split at found
  · rename_i current
    subst i
    split at found
    · contradiction
    · rename_i kept
      cases found
      have size := fits _ _ hit
      rw [credit,if_pos rfl] at size
      exact stepCredit (s := {x.pool with spent := e.state.ticks}) (c := c) (a := a)
        good active size step live kept
  · rename_i old
    split at found
    · split at found
      · rw [startsEmpty found]; exact Nat.zero_le _
      · exact prev old found
    · exact prev old found

#print axioms freshFits
#print axioms stepCredit
#print axioms commitFits
end Makoto.S1.Cooperative.Network.Registry.LockStack
