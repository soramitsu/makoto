import HostScheduleResultQueue

/-! Each cooperative answer preserves all stored worker results. A completed
    task may only add its own returned value, including at a scheduler switch. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

theorem sleeping (stored : Held R s) (answer : Meta V × Option V) :
    Held R (block s answer) := by
  rcases answer with ⟨m,v⟩
  cases v <;> exact stored

variable [DecidableEq V]

theorem synchronization (stored : Held R s) (c : Codes V) (a : Answer V) (op : SyncOp) :
    Held R (sync c s a op) := by
  cases op with
  | TaskJoin => exact joinOrDrop stored _ true
  | TaskDetach => exact joinOrDrop stored _ false
  | TaskUnpark =>
    simp only [sync]
    split
    · exact stored
    refine updated stored a.arg (unpark c) ?_
    intro x
    unfold unpark
    (repeat' split) <;> exact ⟨rfl,rfl⟩
  | TaskPark =>
    exact sleeping stored (park c s.now a.arg s.current)
  | TaskCancel =>
    refine updated stored a.arg (cancel c) ?_
    intro x
    unfold cancel
    split <;> exact ⟨rfl,rfl⟩
  | TaskYield | TaskCurrent | TaskId | RuntimeWorkers | AtomicNew | MutexNew => exact stored
  | _ => simp only [sync]; split <;> exact stored

theorem effects (stored : Held R s) (c : Codes V) (a : Answer V) (op : Op) :
    Held R (effect c s a op) := by
  cases op with
  | spawn fid =>
    simp only [effect,spawn]
    split
    · exact inserted stored {id := s.next} (by simp)
    exact stored
  | sync o => exact synchronization stored c a o
  | sleep r =>
    exact sleeping stored (sleep c s.now a.arg r s.current)
  | enterLock => simp only [effect]; split <;> exact stored
  | _ => exact stored

omit [DecidableEq V] in
theorem switch (stored : Held R s) (current : s.current.result = none) :
    Held R (switchOut c s) := by
  unfold switchOut
  split
  · exact scheduled (inserted stored _ (by simp [current]))
  exact stored

theorem transitResult (stored : Held R s) (ok : Valid P s) (status : Raw.Status)
    (mark : Raw.Mark) (produced : status = .returned → R s.current.id a.value) :
    Held R (transit c s a op status mark) := by
  cases status with
  | abort => exact stored
  | returned => exact completed stored _ (produced rfl)
  | running => exact effects stored c a op
  | switched =>
    let t := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    change Held R (switchOut c t)
    apply switch
    · cases mark with
      | wait => exact stored
      | ret =>
        simp only [t,unlock]
        split
        · exact stored
        split <;> exact stored
      | _ => exact effects stored c a op
    · cases mark with
      | wait => exact ok.1
      | ret => exact (unlocked ok a.value).1
      | _ => exact (localEffect (Q := fun _ => True) ok c a op
          (fun _ _ _ => trivial) (fun _ _ _ => trivial)).1

#print axioms sleeping
#print axioms synchronization
#print axioms effects
#print axioms switch
#print axioms transitResult
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
