import HostLockSync

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

/-- A deadlock has two distinct explanations. A lock is entered
    a second time, or scheduling has no ready or timed candidate. -/
def Cause (arg : Nat) (op : Op) (s : Pool V) :=
  (op = .enterLock ∧ arg ∈ s.locks ∧ s.cells arg = some none) ∨
  (s.locks = [] ∧ Stalled s.rest)

def Checked (a : Answer V) (op : Op) (s : Pool V) :=
  Good s ∧ (s.stop = .deadlock → Cause a.arg op s)

variable {a : Answer V} {op : Op}

theorem stayed (ok : Good s) (active : s.stop = .live) : Checked a op s :=
  ⟨ok,by simp [active]⟩

theorem fromRecord (ok : Good s) (active : s.stop = .live) (w : Option V) :
    Checked a op (record s w) := by
  cases w <;> exact stayed ok active

theorem planned (ok : Good s) (active : s.stop = .live) :
    Checked a op (schedule c s) := by
  unfold schedule
  split
  · exact ⟨ok,by simp [invalid]⟩
  · rename_i clear
    have free : s.locks = [] := by simpa using clear
    split
    · rename_i stalled
      exact ⟨ok,fun _ => .inr ⟨free,(blockedIff _ _).mp stalled⟩⟩
    · apply fromRecord
      · exact ok
      · exact active

theorem handoff (ok : Good s) (active : s.stop = .live) (v : V) :
    Checked a op (finish c s v) := by
  unfold finish
  split
  · exact ⟨ok,by simp⟩
  · apply planned
    · (repeat' split) <;> exact ok
    · (repeat' split) <;> exact active

theorem delayed (pass : Checked a op s) : Checked a op (switchOut c s) := by
  unfold switchOut
  split
  · apply planned
    · exact pass.1
    · assumption
  · exact pass

theorem unlockChecked (ok : Good s) (active : s.stop = .live) (v : V) :
    Checked a op (unlock s v) := by
  refine ⟨leave ok _,?_⟩
  unfold unlock
  (repeat' split) <;> simp [active,invalid]

theorem effectChecked [DecidableEq V] (ok : Good s) (active : s.stop = .live)
    (a : Answer V) (op : Op) : Checked a op (effect c s a op) := by
  have sound : Good (effect c s a op) := by
    cases op with
    | sync o => exact synchronized ok a o
    | sleep _ => apply recordGood; exact ok
    | enterLock => exact locked ok a
    | spawn _ => simp only [effect,spawn]; split <;> exact ok
    | _ => exact ok
  refine ⟨sound,?_⟩
  cases op with
  | sync o =>
    cases o <;> simp only [effect,sync,joinOrDetach,block,record] <;>
      (repeat' split) <;> simp [active,answer,invalid,remove,replace]
  | enterLock =>
    simp only [effect]
    split
    · rename_i bad
      cases has : s.cells a.arg with
      | none => simp
      | some opt =>
        cases opt with
        | none => exact fun _ => .inl ⟨rfl,(ok.held _).mp has,has⟩
        | some w => simp [Cells.lock,has] at bad
    · simp [answer,active]
  | _ =>
    simp only [effect,spawn,block,record]
    (repeat' split) <;> simp [answer,save,active]

#print axioms stayed
#print axioms fromRecord
#print axioms planned
#print axioms handoff
#print axioms delayed
#print axioms unlockChecked
#print axioms effectChecked
end Makoto.S1.Cooperative.Network.Registry.LockStack
