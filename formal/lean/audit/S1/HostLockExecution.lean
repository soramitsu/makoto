import HostLockDeadlock

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable [DecidableEq V] {C : Type} {cur : Raw.Cursor C} {p : Program}
    {b : Raw.Budget} {x : System C V}

theorem transition (ok : Good s) (active : s.stop = .live)
    (a : Answer V) (op : Op) (status : Raw.Status) (mark : Raw.Mark) :
    Checked a op (transit c s a op status mark) := by
  cases status with
  | abort => exact ⟨ok,by simp [transit]⟩
  | returned => exact handoff ok active _
  | running => exact effectChecked ok active a op
  | switched =>
    let t := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    apply delayed (s := t) (c := c)
    unfold t
    cases mark with
    | wait => exact stayed ok active
    | ret => exact unlockChecked ok active _
    | _ => exact effectChecked ok active a op

theorem dispatched (ok : Good x.pool) (active : x.pool.stop = .live)
    (a : Answer V) (q : Raw.Config C) (hit : x.stack x.pool.current.id = some q) :
    Checked a (command cur p q) (tick cur p b c x a).pool := by
  simp only [tick,active,hit]
  apply transition
  · exact ok
  · exact active

theorem preserve (ok : Good x.pool) (a : Answer V) : Good (tick cur p b c x a).pool := by
  cases active : x.pool.stop with
  | live =>
    cases hit : x.stack x.pool.current.id with
    | none => simp only [tick,active,hit]; exact ok
    | some cfg => exact (dispatched ok active a cfg hit).1
  | _ => simp only [tick,active]; exact ok

theorem maintained (ok : Good x.pool) (answers : List (Answer V)) :
    Good (run cur p b c x answers).pool := by
  induction answers generalizing x with
  | nil => exact ok
  | cons a xs ih => exact ih (preserve ok a)

theorem invariant (seed : Seed) (fid : Nat) (answers : List (Answer V)) :
    Good (run cur p b c (initial cur p fid seed) answers).pool := by
  apply maintained
  exact ⟨fun _ _ => rfl,fun _ => by simp [initial],List.nodup_nil⟩

#print axioms transition
#print axioms dispatched
#print axioms preserve
#print axioms maintained
#print axioms invariant
end Makoto.S1.Cooperative.Network.Registry.LockStack
