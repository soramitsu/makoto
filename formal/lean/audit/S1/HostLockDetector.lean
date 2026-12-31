import HostLockSource

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

def badSync (s : Pool V) (i : Nat) : SyncOp → Bool
  | .TaskJoin | .TaskDetach => (s.rest.find? (fun t => t.status.id == i)).isNone
  | .MutexIntoInner | .AtomicIntoInner | .AtomicLoad | .AtomicStore
  | .AtomicSwap | .AtomicCompareExchange | .AtomicFetchAddWrap => (s.cells i).join.isNone
  | _ => false

theorem badSyncIff (s : Pool V) (i : Nat) (op : SyncOp) :
    badSync s i op = true ↔ invalidSync s i op := by
  cases op <;> simp [badSync,invalidSync]
  all_goals
    cases s.cells i with
    | none => simp
    | some v => cases v <;> simp

def missing (s : Pool V) (i : Nat) : Op → Bool
  | .enterLock => (s.cells i).isNone
  | .sync op => badSync s i op
  | _ => false

def invalidTurn (s : Pool V) (i : Nat) (op : Op) : Bool :=
  match op with
  | .enterLock => match s.cells i with
    | some none => false
    | _ => true
  | _ => missing s i op || !s.locks.isEmpty

def reject (s : Pool V) (i : Nat) (op : Op) (status : Raw.Status) (mark : Raw.Mark) : Bool :=
  match status with
  | .abort _ => false
  | .returned => s.current.id != 1 && !s.locks.isEmpty
  | .running => missing s i op
  | .switched => match mark with
    | .wait => !s.locks.isEmpty
    | .ret => s.locks.length != 1
    | _ => invalidTurn s i op

theorem missingIff (s : Pool V) (i : Nat) (op : Op) :
    missing s i op = true ↔ badEffect s i op := by
  cases op <;> simp [missing,badEffect,badSyncIff]

theorem turnIff (s : Pool V) (i : Nat) (op : Op) :
    invalidTurn s i op = true ↔ badDispatch s i op := by
  cases op with
  | enterLock =>
    cases has : s.cells i with
    | none => simp [invalidTurn,badDispatch,has]
    | some v => cases v <;> simp [invalidTurn,badDispatch,has]
  | _ => simp [invalidTurn,badDispatch,missingIff]

theorem rejectIff (s : Pool V) (i : Nat) (op : Op) (status : Raw.Status) (mark : Raw.Mark) :
    reject s i op status mark = true ↔ refuses s i op status mark := by
  cases status with
  | switched => cases mark <;> simp [reject,refuses,turnIff]
  | _ => simp [reject,refuses,missingIff]

theorem tested [DecidableEq V] (ok : Good s) (live : s.stop = .live)
    (a : Answer V) (op : Op) (status : Raw.Status) (mark : Raw.Mark) :
    reject s a.arg op status mark = true ↔ (transit c s a op status mark).stop = .invalid :=
  (rejectIff _ _ _ _ _).trans (invalidIff ok live a op status mark).symm

#print axioms badSyncIff
#print axioms missingIff
#print axioms turnIff
#print axioms rejectIff
#print axioms tested
end Makoto.S1.Cooperative.Network.Registry.LockStack
