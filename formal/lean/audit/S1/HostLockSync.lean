import HostLockStack

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

theorem consume (ok : Inv h xs n) (got : Cells.take h i = some (v,k)) :
    Inv k xs n := by
  unfold Cells.take at got
  split at got <;> try contradiction
  rename_i val has
  cases got
  exact update ok has none (by simp)

theorem leave (ok : Good s) (v : V) : Good (unlock s v) := by
  unfold unlock
  split
  · exact ok
  · rename_i i tail eq
    unfold Good at ok
    rw [eq] at ok
    obtain ⟨after,out,valid⟩ := release ok v
    rw [out]
    exact valid

theorem locked (ok : Good s) (a : Answer V) [DecidableEq V] :
    Good (effect c s a .enterLock) := by
  simp only [effect]
  split
  · exact ok
  · exact acquire ok (by assumption)

theorem swap {Q : Type} [DecidableEq V] (ok : Inv h xs n)
    {r : Q} {op : Tasks.Atomic Q V} {wrap : V → V → V}
    (got : Cells.atomic wrap h i op = some (r,k)) : Inv k xs n := by
  cases old : h i with
  | none => simp [Cells.atomic,old] at got
  | some z =>
    cases z with
    | none => simp [Cells.atomic,old] at got
    | some x =>
      rw [Cells.commits _ _ _ _ _ old] at got
      cases got
      exact update ok old _ (by simp)

theorem keep (ok : Good s) (i : Nat) (join : Bool) :
    Good (joinOrDetach s i join) := by
  unfold joinOrDetach
  (repeat' split) <;> exact ok

theorem recordGood (ok : Good s) (w : Option V) : Good (record s w) := by
  cases w <;> exact ok

theorem synchronized [DecidableEq V] (ok : Good s) (a : Answer V) (op : SyncOp) :
    Good (sync c s a op) := by
  cases op with
  | TaskJoin | TaskDetach => exact keep ok _ _
  | TaskPark => apply recordGood; exact ok
  | MutexNew | AtomicNew => exact allocate ok _
  | MutexIntoInner | AtomicIntoInner =>
    simp only [sync]
    split
    · exact ok
    · exact consume ok (by assumption)
  | _ =>
    simp only [sync]
    first | exact ok | split <;> first | exact ok | exact swap ok (by assumption)

#print axioms consume
#print axioms leave
#print axioms locked
#print axioms swap
#print axioms keep
#print axioms recordGood
#print axioms synchronized
end Makoto.S1.Cooperative.Network.Registry.LockStack
