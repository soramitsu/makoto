import HostScheduleResultBuffered

/-! Unpark and cancellation preserve an already queued join value, even if
    they address its owner. The other local effects preserve it as well. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable {i : Nat} {v : V}

theorem keepSaved (h : Buffered s i v) (m : Meta V) : Buffered (save s m) i v := by
  obtain ⟨j,mem,ready⟩ := h
  exact ⟨j,(saved s m).mem_iff.mpr (List.mem_cons_of_mem _ mem),ready⟩

theorem keepBlocked (h : Buffered s i v) (r : Meta V × Option V) :
    Buffered (block s r) i v := by
  rcases r with ⟨m,x⟩
  cases x <;> exact h

variable [DecidableEq V]

theorem keepSync (valid : Valid P s) (h : Buffered s i v) (c : Codes V)
    (a : Answer V) (op : SyncOp) : Buffered (sync c s a op) i v := by
  cases op with
  | TaskJoin => exact preserveJoin valid h _ true
  | TaskDetach => exact preserveJoin valid h _ false
  | TaskUnpark =>
    simp only [sync]
    split
    · exact h
    refine preserveEdit h a.arg (unpark c) ?_
    intro m _ eq empty awake payload
    simp [unpark,eq,empty,awake,payload]
  | TaskPark => exact keepBlocked h (park c s.now a.arg s.current)
  | TaskCancel =>
    refine preserveEdit h a.arg (cancel c) ?_
    intro m _ eq empty awake payload
    simp [cancel,eq,empty,awake,payload]
  | TaskYield | TaskCurrent | TaskId | RuntimeWorkers | AtomicNew | MutexNew => exact h
  | _ => simp only [sync]; split <;> exact h

theorem keepEffect (valid : Valid P s) (h : Buffered s i v) (c : Codes V)
    (a : Answer V) (op : Op) : Buffered (effect c s a op) i v := by
  cases op with
  | spawn fid =>
    simp only [effect,spawn]
    split
    · exact keepSaved h {id := s.next}
    exact h
  | sync o => exact keepSync valid h c a o
  | sleep r => exact keepBlocked h (sleep c s.now a.arg r s.current)
  | enterLock => simp only [effect]; split <;> exact h
  | _ => exact h

#print axioms keepSaved
#print axioms keepBlocked
#print axioms keepSync
#print axioms keepEffect
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
