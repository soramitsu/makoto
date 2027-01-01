import WindowsWorkerRegistry

/-! Replay a proposed lock history. Both the event and its observed
    effect must match, including the caller and exact copied value. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 2000000

deriving instance DecidableEq for Event
deriving instance DecidableEq for Effect

namespace Links
variable {V : Type} [DecidableEq V]

def applyChange (s : State V) : Change V → Option (State V)
  | .fail => some s
  | .skip => if s.last + 1 < 2^64 then some ⟨s.last+1,s.rows⟩ else none
  | .spawn i => if s.last + 1 < 2^64 then some (link s i) else none
  | .update i a e =>
    if 1 < i ∧ a ≠ .reserve i then
      match step (find i s.rows) a with
      | some (v,actual) => if actual = e then some ⟨s.last,write i v s.rows⟩ else none
      | none => none
    else none

def check (s : State V) : List (Change V) → Option (State V)
  | [] => some s
  | a::xs => (applyChange s a).bind fun t => check t xs

variable {s t : State V} {a : Change V} {xs : List (Change V)}

theorem applied : applyChange s a = some t ↔ Step s a t := by
  constructor
  · cases a with
    | fail =>
      intro ok
      cases Option.some.inj ok
      exact .fail
    | skip =>
      simp [applyChange]
      rintro room rfl
      rw [← undone s 0]
      exact .rollback 0 room
    | spawn i =>
      simp [applyChange]
      rintro room rfl
      exact .launch i room
    | update i a e =>
      simp only [applyChange]
      split
      · rename_i good
        cases h : step (find i s.rows) a with
        | none => simp
        | some pair =>
          obtain ⟨v,actual⟩ := pair
          simp
          rintro rfl rfl
          exact .update good.1 good.2 h
      · simp
  · intro move
    cases move with
    | fail => rfl
    | rollback i room => simp [applyChange,room,undone]
    | launch i room => simp [applyChange,room]
    | update worker other go => simp [applyChange,worker,other,go]

theorem checked : check s xs = some t ↔ Trace s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h
      cases Option.some.inj h
      exact .nil _
    · intro h
      cases h
      rfl
  | cons a xs ih =>
    rw [check,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u,go,tail⟩
      exact .cons (applied.mp go) (ih.mp tail)
    · intro h
      cases h with
      | cons go tail => exact ⟨_,applied.mpr go,ih.mpr tail⟩

#print axioms applied
#print axioms checked
end Links
end Makoto.S1.Cooperative.Lifecycle.Windows
