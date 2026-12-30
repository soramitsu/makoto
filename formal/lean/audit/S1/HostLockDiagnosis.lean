import HostLockSwitch

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable [DecidableEq V]

theorem syncLive (live : s.stop = .live) (a : Answer V) (op : SyncOp) :
    (sync c s a op).locks = s.locks ∧
    ((sync c s a op).stop = .live ∨ (sync c s a op).stop = .invalid) := by
  cases op with
  | TaskPark =>
    have aux (r : Meta V × Option V) : (block s r).locks = s.locks ∧
        ((block s r).stop = .live ∨ (block s r).stop = .invalid) := by
      unfold block record
      split <;> exact ⟨rfl,.inl live⟩
    exact aux _
  | _ =>
    simp only [sync,joinOrDetach]
    (repeat' split) <;> first | exact ⟨rfl,.inl live⟩ | exact ⟨rfl,.inr rfl⟩

def badDispatch (s : Pool V) (i : Nat) (op : Op) :=
  match op with
  | .enterLock => s.cells i ≠ some none
  | _ => badEffect s i op ∨ s.locks ≠ []

theorem changedInvalid (live : s.stop = .live) (a : Answer V) (op : Op) :
    (switchOut c (effect c s a op)).stop = .invalid ↔ badDispatch s a.arg op := by
  rw [switchInvalid,effectInvalid live]
  cases op with
  | enterLock =>
    simp only [badDispatch,badEffect,effect]
    cases has : s.cells a.arg with
    | none => simp [Cells.lock,has]
    | some z => cases z <;> simp [Cells.lock,has,answer,live]
  | sync o =>
    obtain ⟨locks,out⟩ := syncLive (c := c) live a o
    change invalidSync s a.arg o ∨
        ((sync c s a o).stop = .live ∧ (sync c s a o).locks ≠ []) ↔
      invalidSync s a.arg o ∨ s.locks ≠ []
    rw [locks]
    rcases out with yes|no
    · simp [yes]
    · simp [(syncInvalid live a o).mp no]
  | _ =>
    simp only [badDispatch,effect,spawn,block]
    (repeat' split) <;> simp [answer,save,live,record] <;>
      (repeat' split) <;> simp

def refuses (s : Pool V) (i : Nat) (op : Op) (status : Raw.Status) (mark : Raw.Mark) : Prop :=
  match status with
  | .abort _ => False
  | .returned => s.current.id ≠ 1 ∧ s.locks ≠ []
  | .running => badEffect s i op
  | .switched => match mark with
    | .wait => s.locks ≠ []
    | .ret => s.locks.length ≠ 1
    | _ => badDispatch s i op

theorem invalidIff (ok : Good s) (live : s.stop = .live) (a : Answer V) (op : Op)
    (status : Raw.Status) (mark : Raw.Mark) :
    (transit c s a op status mark).stop = .invalid ↔ refuses s a.arg op status mark := by
  cases status with
  | abort => simp [transit,refuses]
  | returned => exact workerInvalid live _
  | running => exact effectInvalid live _ _
  | switched =>
    cases mark with
    | ret => exact unlockInvalid ok live _
    | wait =>
      change (switchOut c s).stop = .invalid ↔ s.locks ≠ []
      simp [switchInvalid,live]
    | _ => exact changedInvalid live _ _

#print axioms syncLive
#print axioms changedInvalid
#print axioms invalidIff
end Makoto.S1.Cooperative.Network.Registry.LockStack
