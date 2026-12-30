import HostLockBalanced
import HostLockRestores

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

open Simulation

theorem switchedClean (live : (schedule c s).stop = .live) :
    (schedule c s).locks = [] := by
  have recorded (t : Pool V) (w : Option V) : (record t w).locks = t.locks := by
    cases w <;> rfl
  unfold schedule at live ⊢
  split
  · rename_i h
    rw [if_pos h] at live
    contradiction
  · rename_i no
    have clear : s.locks = [] := by simpa using no
    split
    · exact clear
    · rw [recorded]
      exact clear

theorem finishedClean (live : (finish c s v).stop = .live) :
    (finish c s v).locks = [] := by
  unfold finish at live ⊢
  split
  · rename_i h
    rw [if_pos h] at live
    contradiction
  · rename_i h
    rw [if_neg h] at live
    exact switchedClean live

theorem unlockedClean (live : (switchOut c s).stop = .live) :
    (switchOut c s).locks = [] := by
  have clear := switching live
  unfold switchOut at live ⊢
  rw [clear.1] at live ⊢
  exact switchedClean live

variable [DecidableEq V]

theorem clean (away : e.status ≠ .running)
    (live : (transit c s a op e.status e.mark).stop = .live) :
    (transit c s a op e.status e.mark).locks = [] := by
  cases status : e.status with
  | running => contradiction
  | abort _ => simp [status,transit] at live
  | returned => rw [status] at live; exact finishedClean live
  | switched =>
    rw [status] at live
    let t := match e.mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    exact unlockedClean (s := t) live

#print axioms switchedClean
#print axioms finishedClean
#print axioms unlockedClean
#print axioms clean
end Makoto.S1.Cooperative.Network.Registry.LockStack
