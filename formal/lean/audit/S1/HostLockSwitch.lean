import HostLockRejection

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

theorem loggedStop (s : Pool V) (w : Option V) : (record s w).stop = s.stop := by
  cases w <;> rfl

theorem schedulerInvalid (live : s.stop = .live) :
    (schedule c s).stop = .invalid ↔ s.locks ≠ [] := by
  unfold schedule
  split
  · rename_i h
    exact iff_of_true rfl (by simpa using h)
  · rename_i h
    have clear : s.locks = [] := by simpa using h
    split
    · simp [clear]
    · rw [loggedStop]
      simp [clear,live]

theorem workerInvalid (live : s.stop = .live) (v : V) :
    (finish c s v).stop = .invalid ↔ s.current.id ≠ 1 ∧ s.locks ≠ [] := by
  unfold finish
  split
  · rename_i main
    simp [main]
  · rename_i other
    rw [and_iff_right other,schedulerInvalid]
    · (repeat' split) <;> rfl
    · (repeat' split) <;> exact live

theorem switchInvalid :
    (switchOut c s).stop = .invalid ↔
      s.stop = .invalid ∨ (s.stop = .live ∧ s.locks ≠ []) := by
  unfold switchOut
  cases status : s.stop with
  | live => rw [schedulerInvalid (s := save s s.current) (c := c) status]; simp [save]
  | _ => simp [status]

theorem unlockInvalid (ok : Good s) (live : s.stop = .live) (v : V) :
    (switchOut c (unlock s v)).stop = .invalid ↔ s.locks.length ≠ 1 := by
  rw [switchInvalid]
  unfold unlock
  cases eq : s.locks with
  | nil => simp [invalid]
  | cons i xs =>
    unfold Good at ok
    rw [eq] at ok
    obtain ⟨after,opened,_⟩ := release ok v
    simp [opened,live]

def badEffect (s : Pool V) (i : Nat) : Op → Prop
  | .enterLock => s.cells i = none
  | .sync op => invalidSync s i op
  | _ => False

theorem effectInvalid [DecidableEq V] (live : s.stop = .live) (a : Answer V) (op : Op) :
    (effect c s a op).stop = .invalid ↔ badEffect s a.arg op := by
  cases op with
  | sync x => exact syncInvalid live a x
  | enterLock =>
    simp only [effect,badEffect]
    cases has : s.cells a.arg with
    | none => simp [Cells.lock,has]
    | some z => cases z <;> simp [Cells.lock,has,answer,live]
  | _ =>
    simp only [effect,badEffect,spawn,block,record]
    (repeat' split) <;> simp [answer,save,live]

#print axioms loggedStop
#print axioms schedulerInvalid
#print axioms workerInvalid
#print axioms switchInvalid
#print axioms unlockInvalid
#print axioms effectInvalid
end Makoto.S1.Cooperative.Network.Registry.LockStack
