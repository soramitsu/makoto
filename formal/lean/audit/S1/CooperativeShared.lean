import CooperativeCore

/-! Scheduler-level frame and value preservation. No scheduling or
    termination hypothesis appears in the value condition. -/
namespace Makoto.S1.Cooperative.Network
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {V C : Type} (P : Nat → V → Prop)

def Values (h : Cells.Store V) := ∀ i v, h i = some (some v) → P i v

theorem installValue (h : Cells.Store V) (ok : Values P h) (i : Nat) (v : V)
    (good : P i v) : Values P (Cells.write h i (some (some v))) := by
  intro j x atJ
  rw [Cells.write] at atJ
  split at atJ
  · rename_i eq
    subst j
    cases atJ
    exact good
  · exact ok j x atJ

theorem clearValue (h : Cells.Store V) (ok : Values P h) (i : Nat)
    (slot : Option (Option V)) (empty : slot = none ∨ slot = some none) :
    Values P (Cells.write h i slot) := by
  intro j x atJ
  rw [Cells.write] at atJ
  split at atJ
  · rcases empty with rfl | rfl <;> cases atJ
  · exact ok j x atJ

/-- Check only writes. A failed compare-exchange may be assigned a
    non-admissible replacement because no value is installed. -/
def Inputs (s : Pool V) (a : Answer V) : Op → Prop
  | .sync .MutexNew | .sync .AtomicNew => P s.newCell a.value
  | .sync .AtomicStore | .sync .AtomicSwap => P a.arg a.value
  | .sync .AtomicCompareExchange => s.cells a.arg = some (some a.value) → P a.arg a.replacement
  | .sync .AtomicFetchAddWrap => ∀ v, P a.arg v → P a.arg (a.wrap v a.value)
  | _ => True

def Admissible (s : Pool V) (a : Answer V) (op : Op) (status : Raw.Status) (mark : Raw.Mark) :=
  match status with
  | .running => Inputs P s a op
  | .switched =>
    match mark with
    | .wait => True
    | .ret => ∀ i more, s.locks = i::more → P i a.value
    | _ => Inputs P s a op
  | _ => True

theorem recordCells (s : Pool V) (v : Option V) : (record s v).cells = s.cells := by
  cases v <;> rfl

theorem scheduleCells (c : Codes V) (s : Pool V) : (schedule c s).cells = s.cells := by
  unfold schedule
  split
  · rfl
  · split
    · rfl
    · exact recordCells _ _

theorem finishCells (c : Codes V) (s : Pool V) (v : V) : (finish c s v).cells = s.cells := by
  unfold finish
  split
  · rfl
  · rw [scheduleCells]
    split
    · rfl
    · split <;> rfl

theorem admitsUnlock (s : Pool V) (x : V) (ok : Values P s.cells)
    (returned : ∀ i more, s.locks = i::more → P i x) :
    Values P (unlock s x).cells := by
  unfold unlock
  split
  · exact ok
  · rename_i i more seen
    unfold Cells.unlock
    cases s.cells i with
    | none => exact ok
    | some v => cases v <;> first | exact ok | exact installValue P s.cells ok i x (returned i more seen)

variable [DecidableEq V]

theorem syncValues (c : Codes V) (s : Pool V) (a : Answer V) (o : Schema.SyncOp)
    (ok : Values P s.cells) (input : Inputs P s a (.sync o)) :
    Values P (sync c s a o).cells := by
  cases o with
  | TaskJoin | TaskDetach =>
    simp only [sync,joinOrDetach]
    (repeat' split) <;> exact ok
  | TaskUnpark => simp only [sync]; split <;> exact ok
  | TaskPark => simp only [sync,block,recordCells]; exact ok
  | TaskCancel | TaskYield | TaskCurrent | TaskId | RuntimeWorkers => exact ok
  | AtomicNew | MutexNew => exact installValue P _ ok _ _ input
  | AtomicIntoInner | MutexIntoInner =>
    simp only [sync,Cells.take]
    cases s.cells a.arg with
    | none => exact ok
    | some v => cases v <;> first | exact ok | exact clearValue P _ ok a.arg _ (Or.inl rfl)
  | AtomicLoad | AtomicStore | AtomicSwap | AtomicFetchAddWrap | AtomicCompareExchange =>
    cases h : s.cells a.arg with
    | none => simp [sync,Cells.atomic,h,invalid]; exact ok
    | some slot =>
      cases slot with
      | none => simp [sync,Cells.atomic,h,invalid]; exact ok
      | some old =>
        simp only [sync,Cells.atomic,h,Option.pure_def]
        first
        | exact ok
        | exact installValue P _ ok _ _ input
        | exact installValue P _ ok a.arg (a.wrap old a.value) (input old (ok _ _ h))
        | by_cases eq : old = a.value
          · subst old
            simp [answer]
            exact installValue P _ ok _ _ (input h)
          · simp [eq,answer]; exact ok

theorem effectValues (c : Codes V) (s : Pool V) (a : Answer V) (op : Op)
    (ok : Values P s.cells) (input : Inputs P s a op) : Values P (effect c s a op).cells := by
  cases op with
  | sync o => exact syncValues P c s a o ok input
  | sleep r => simp only [effect,block,recordCells]; exact ok
  | spawn => simp only [effect,spawn]; split <;> exact ok
  | enterLock =>
    simp only [effect,Cells.lock]
    cases s.cells a.arg with
    | none => exact ok
    | some v => cases v <;> first | exact ok | exact clearValue P _ ok a.arg _ (Or.inr rfl)
  | _ => exact ok

theorem transitionValues (c : Codes V) (s : Pool V) (a : Answer V) (op : Op)
    (status : Raw.Status) (mark : Raw.Mark)
    (ok : Values P s.cells) (input : Admissible P s a op status mark) :
    Values P (transit c s a op status mark).cells := by
  cases status with
  | abort => exact ok
  | returned => simp only [transit,finishCells]; exact ok
  | running => exact effectValues P _ _ _ _ ok input
  | switched =>
    have keeps (t : Pool V) (yes : Values P t.cells) :
        Values P (match t.stop with
          | .live => schedule c (save t t.current)
          | _ => t).cells := by
      split
      · rw [scheduleCells]; exact yes
      · exact yes
    apply keeps
    cases mark with
    | wait => exact ok
    | ret => exact admitsUnlock P s a.value ok input
    | _ => exact effectValues P _ _ _ _ ok input

/-- There is no need to assume validity of an absent task or a statement
    never executed. The write condition is imposed at the actual dynamic
    instruction, on the active task's resolved operand. -/
def Allowed (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (s : System C V) (a : Answer V) : Prop :=
  ∀ x, s.stack s.pool.current.id = some x →
    let op := command cur p x
    let e := Raw.step cur p b (advise s.pool a op) {x with ticks := s.pool.spent}
    Admissible P s.pool a op e.status e.mark

theorem tickValues (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (a : Answer V)
    (ok : Values P s.pool.cells) (allowed : Allowed P cur p b s a) :
    Values P (tick cur p b c s a).pool.cells := by
  unfold tick
  split
  · split
    · exact ok
    · rename_i x found
      let op := command cur p x
      let e := Raw.step cur p b (advise s.pool a op) {x with ticks := s.pool.spent}
      have ready : Admissible P {s.pool with spent := e.state.ticks} a op e.status e.mark := by
        have h : Admissible P s.pool a op e.status e.mark := allowed x found
        have change : ∀ st mark, Admissible P {s.pool with spent := e.state.ticks} a op st mark =
            Admissible P s.pool a op st mark := by
          have same : Inputs P {s.pool with spent := e.state.ticks} a op = Inputs P s.pool a op := by
            cases op with
            | sync o => cases o <;> rfl
            | _ => rfl
          intro st mark
          cases st <;> cases mark <;> first | rfl | exact same
        rw [change]
        exact h
      exact transitionValues P c _ _ _ _ _ ok ready
  · exact ok

def Permitted (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (c : Codes V) :
    System C V → List (Answer V) → Prop
  | _,[] => True
  | s,a::xs => Allowed P cur p b s a ∧ Permitted cur p b c (tick cur p b c s a) xs

theorem interleavings (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget)
    (c : Codes V) (s : System C V) (xs : List (Answer V))
    (ok : Values P s.pool.cells) (allowed : Permitted P cur p b c s xs) :
    Values P (run cur p b c s xs).pool.cells := by
  induction xs generalizing s with
  | nil => exact ok
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := allowed
    exact ih _ (tickValues P cur p b c s a ok head) tail

#print axioms installValue
#print axioms clearValue
#print axioms recordCells
#print axioms scheduleCells
#print axioms finishCells
#print axioms admitsUnlock
#print axioms syncValues
#print axioms effectValues
#print axioms transitionValues
#print axioms tickValues
#print axioms interleavings
end Makoto.S1.Cooperative.Network

