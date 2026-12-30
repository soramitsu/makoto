import HostLockRestores

/-! Scheduling, completion and every local operation preserve the charge
    committed by the raw machine. Only a successful spawn can advance
    the task cursor. These properties hold even on terminal transitions. -/
namespace Makoto.S1.Cooperative.Network.Registry.Fuel
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type}

private def Same (s t : Pool V) := t.spent = s.spent ∧ t.next = s.next

private theorem recorded (s : Pool V) (v : Option V) : Same s (record s v) := by
  cases v <;> exact ⟨rfl,rfl⟩

private theorem scheduled (c : Codes V) (s : Pool V) : Same s (schedule c s) := by
  refine ⟨?_,cursor _ _⟩
  unfold schedule
  split
  · rfl
  split
  · rfl
  exact (recorded _ _).1

private theorem finished (c : Codes V) (s : Pool V) (v : V) : Same s (finish c s v) := by
  simp only [finish]
  split
  · exact ⟨rfl,rfl⟩
  unfold Same
  rw [(scheduled c _).1,cursor]
  (repeat' split) <;> exact ⟨rfl,rfl⟩

private theorem joined (s : Pool V) (i : Nat) (wait : Bool) : Same s (joinOrDetach s i wait) := by
  unfold joinOrDetach
  (repeat' split) <;> exact ⟨rfl,rfl⟩

variable [DecidableEq V]

private theorem synced (c : Codes V) (s : Pool V) (a : Answer V) (op : SyncOp) :
    Same s (sync c s a op) := by
  cases op with
  | TaskJoin => exact joined _ _ true
  | TaskDetach => exact joined _ _ false
  | TaskPark => exact recorded _ _
  | TaskCancel | TaskYield | TaskCurrent | TaskId | RuntimeWorkers | AtomicNew | MutexNew =>
    exact ⟨rfl,rfl⟩
  | _ => simp only [sync]; split <;> exact ⟨rfl,rfl⟩

private def Charge (s t : Pool V) (op : Op) :=
  t.spent = s.spent ∧ (t.next = s.next ∨ (t.next = s.next+1 ∧ ∃ i, op = .spawn i))

omit [DecidableEq V] in
private theorem Same.charge {s t : Pool V} {op : Op} (h : Same s t) : Charge s t op :=
  ⟨h.1,.inl h.2⟩

private theorem localCharge (c : Codes V) (s : Pool V) (a : Answer V) (op : Op) :
    Charge s (effect c s a op) op := by
  cases op with
  | spawn i =>
    simp only [effect,spawn]
    split
    · exact ⟨rfl,.inr ⟨rfl,i,rfl⟩⟩
    exact ⟨rfl,.inl rfl⟩
  | sync op => exact (synced c s a op).charge
  | sleep => exact (recorded _ _).charge
  | enterLock => simp only [effect]; split <;> exact ⟨rfl,.inl rfl⟩
  | _ => exact ⟨rfl,.inl rfl⟩

omit [DecidableEq V] in
private theorem switched {s t : Pool V} {op : Op} (c : Codes V) (h : Charge s t op) :
    Charge s (switchOut c t) op := by
  refine ⟨?_,by rw [switchCursor]; exact h.2⟩
  unfold switchOut
  split
  · exact (scheduled _ _).1.trans h.1
  exact h.1

private theorem transition (c : Codes V) (s : Pool V) (a : Answer V)
    (op : Op) (status : Raw.Status) (mark : Raw.Mark) :
    Charge s (transit c s a op status mark) op := by
  cases status with
  | abort => exact ⟨rfl,.inl rfl⟩
  | returned => exact (finished c s a.value).charge
  | running => exact localCharge c s a op
  | switched =>
    let t := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    apply switched (t := t) c
    unfold t
    cases mark with
    | wait => exact ⟨rfl,.inl rfl⟩
    | ret => simp only [unlock]; (repeat' split) <;> exact ⟨rfl,.inl rfl⟩
    | _ => exact localCharge c s a op

theorem transitSpent (c : Codes V) (s : Pool V) (a : Answer V)
    (op : Op) (status : Raw.Status) (mark : Raw.Mark) :
    (transit c s a op status mark).spent = s.spent :=
  (transition c s a op status mark).1

theorem transitNext (c : Codes V) (s : Pool V) (a : Answer V)
    (op : Op) (status : Raw.Status) (mark : Raw.Mark) :
    (transit c s a op status mark).next = s.next ∨
      ((transit c s a op status mark).next = s.next+1 ∧ ∃ i, op = .spawn i) :=
  (transition c s a op status mark).2

theorem liveStatus {c : Codes V} {s : Pool V} {a : Answer V}
    {op : Op} {status : Raw.Status} {mark : Raw.Mark}
    (live : (transit c s a op status mark).stop = .live) :
    ∀ why, status ≠ .abort why := by
  intro why h
  subst status
  contradiction

#print axioms transitSpent
#print axioms transitNext
#print axioms liveStatus
end Makoto.S1.Cooperative.Network.Registry.Fuel
