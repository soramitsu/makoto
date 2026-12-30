import HostLockFrames

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

def Keeps (s t : Pool V) (op : Op) :=
  t.current.id = s.current.id ∧ t.locks.length = s.locks.length + increase op

variable [DecidableEq V]

theorem syncKeeps (s : Pool V) (c : Codes V) (a : Answer V) (o : SyncOp) :
    Keeps s (sync c s a o) (.sync o) := by
  cases o with
  | TaskPark =>
    simp only [sync,park,block,record]
    (repeat' split) <;> exact ⟨rfl,rfl⟩
  | _ =>
    simp only [sync,joinOrDetach]
    (repeat' split) <;> exact ⟨rfl,rfl⟩

theorem effectKeeps (live : (effect c s a op).stop = .live) :
    Keeps s (effect c s a op) op := by
  cases op with
  | sync o => exact syncKeeps s c a o
  | enterLock =>
    simp only [effect] at live ⊢
    split
    · rename_i closed
      rw [closed] at live
      simp only at live
      split at live <;> contradiction
    · exact ⟨rfl,rfl⟩
  | sleep rel =>
    simp only [effect,sleep,block,record]
    (repeat' split) <;> exact ⟨rfl,rfl⟩
  | _ =>
    simp only [effect,spawn]
    (repeat' split) <;> exact ⟨rfl,rfl⟩

#print axioms syncKeeps
#print axioms effectKeeps
end Makoto.S1.Cooperative.Network.Registry.LockStack
