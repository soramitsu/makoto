import HostScheduleOutcome

/-! The scheduler can report deadlock or an invalid operation.
    It cannot manufacture a program return or a Core fault. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
variable {t : Table C V} {op : Op} {e : Raw.Event C} {s : Pool V}

def Local (s : Pool V) :=
  s.stop = .live ∨ s.stop = .deadlock ∨ s.stop = .invalid

theorem recorded (v : Option V) (ok : Local s) : Local (record s v) := by
  cases v <;> exact ok

theorem scheduled (ok : Local s) : Local (schedule c s) := by
  unfold schedule
  split
  · exact .inr (.inr rfl)
  · split
    · exact .inr (.inl rfl)
    · apply recorded
      exact ok

theorem handed (ok : Local s) (other : s.current.id ≠ Tasks.mainId) (v : V) :
    Local (finish c s v) := by
  unfold finish
  change s.current.id ≠ 1 at other
  rw [if_neg other]
  apply scheduled
  (repeat' split) <;> exact ok

theorem afterSwitch (ok : Local s) : Local (switchOut c s) := by
  unfold switchOut
  split
  · apply scheduled
    exact ok
  · exact ok

theorem validUnlock (ok : Local s) (v : V) : Local (unlock s v) := by
  unfold unlock
  split
  · exact .inr (.inr rfl)
  · split
    · exact .inr (.inr rfl)
    · exact ok

variable [DecidableEq V]

theorem syncStatus (ok : Local s) (c : Codes V) (a : Answer V) (op : SyncOp) :
    Local (sync c s a op) := by
  cases op with
  | TaskJoin | TaskDetach =>
    simp only [sync,joinOrDetach]
    (repeat' split) <;> first | exact ok | exact .inr (.inr rfl)
  | TaskPark => apply recorded; exact ok
  | _ =>
    simp only [sync]
    first | exact ok | split <;> first | exact ok | exact .inr (.inr rfl)

theorem effected (ok : Local s) (c : Codes V) (a : Answer V) (op : Op) :
    Local (effect c s a op) := by
  cases op with
  | spawn => simp only [effect,spawn]; split <;> exact ok
  | sync o => exact syncStatus ok c a o
  | sleep => apply recorded; exact ok
  | enterLock =>
    simp only [effect]
    split
    · split
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · exact ok
  | _ => exact ok

theorem classified (ok : Local s) (c : Codes V) (a : Answer V) (op : Op)
    (status : Raw.Status) (mark : Raw.Mark) :
    let out := (transit c s a op status mark).stop
    Local (transit c s a op status mark) ∨
    (status = .returned ∧ s.current.id = Tasks.mainId ∧ out = .returned a.value) ∨
    ∃ why, status = .abort why ∧ out = .fault why := by
  cases status with
  | abort why => exact .inr (.inr ⟨why,rfl,rfl⟩)
  | returned =>
    by_cases main : s.current.id = Tasks.mainId
    · exact .inr (.inl ⟨rfl,main,(Network.entry c s a op mark main).1⟩)
    exact .inl (handed ok main _)
  | running => exact .inl (effected ok c a op)
  | switched =>
    left
    let t := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    apply afterSwitch (s := t) (c := c)
    unfold t
    cases mark with
    | wait => exact ok
    | ret => exact validUnlock ok _
    | _ => exact effected ok c a op

#print axioms scheduled
#print axioms syncStatus
#print axioms effected
#print axioms classified
end Makoto.S1.Cooperative.Network.Registry.Simulation
