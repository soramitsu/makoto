import HostLockTerminal

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

/-- A diagnostic independent of the scheduler. Reads only the
    requested task or cell, never the result of the transition. -/
def invalidSync (s : Pool V) (i : Nat) : SyncOp → Prop
  | .TaskJoin | .TaskDetach => (s.rest.find? (fun t => t.status.id == i)) = none
  | .MutexIntoInner | .AtomicIntoInner | .AtomicLoad | .AtomicStore
  | .AtomicSwap | .AtomicCompareExchange | .AtomicFetchAddWrap =>
    ∀ v, s.cells i ≠ some (some v)
  | _ => False

theorem joining (live : s.stop = .live) (i : Nat) (join : Bool) :
    (joinOrDetach s i join).stop = .invalid ↔
    (s.rest.find? (fun t => t.status.id == i)) = none := by
  unfold joinOrDetach
  split <;> rename_i found
  · simp [found,invalid]
  · (repeat' split) <;> simp [answer,remove,replace,live,found]

theorem denied [DecidableEq V] {Q : Type} (op : Tasks.Atomic Q V)
    (wrap : V → V → V) (h : Cells.Store V) (i : Nat) :
    Cells.atomic wrap h i op = none ↔ ∀ v, h i ≠ some (some v) := by
  cases has : h i with
  | none => simp [Cells.atomic,has]
  | some z =>
    cases z with
    | none => simp [Cells.atomic,has]
    | some v =>
      rw [Cells.commits _ _ _ _ _ has]
      simp

variable [DecidableEq V]

omit [DecidableEq V] in
theorem present {A : Type} {x : A} {z : Option A} (h : z = some x) : z ≠ none := by
  simp [h]

theorem syncInvalid (live : s.stop = .live) (a : Answer V) (op : SyncOp) :
    (sync c s a op).stop = .invalid ↔ invalidSync s a.arg op := by
  cases op with
  | TaskJoin | TaskDetach => exact joining live _ _
  | MutexIntoInner | AtomicIntoInner =>
    simp only [sync,invalidSync]
    cases h : s.cells a.arg with
    | none => simp [Cells.take,h,invalid]
    | some z => cases z <;> simp [Cells.take,h,invalid,answer,live]
  | AtomicLoad | AtomicStore | AtomicSwap | AtomicCompareExchange | AtomicFetchAddWrap =>
    simp only [sync,invalidSync]
    split
    · rename_i h
      exact iff_of_true rfl ((denied _ _ _ _).mp h)
    · rename_i h
      simp only [answer,live]
      have no := mt (denied _ _ _ _).mpr (present h)
      simp [no]
  | _ =>
    simp only [sync,invalidSync,block,record]
    (repeat' split) <;> simp [answer,replace,live]

#print axioms joining
#print axioms denied
#print axioms present
#print axioms syncInvalid
end Makoto.S1.Cooperative.Network.Registry.LockStack
