import HostScheduleTable

/-! Movement of the fresh task cursor distinguishes successful spawn
    from every other transition. Cells have a separate counter. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
variable {t : Table C V} {op : Op} {e : Raw.Event C} {s : Pool V}

def Growth (op : Op) (old new : Nat) :=
  new = old ∨ (new = old+1 ∧ ∃ fid, op = .spawn fid)

theorem finishCursor (s : Pool V) (v : V) : (finish c s v).next = s.next := by
  unfold finish
  split
  · rfl
  · rw [cursor]
    (repeat' split) <;> rfl

theorem unlockCursor (s : Pool V) (v : V) : (unlock s v).next = s.next := by
  unfold unlock
  (repeat' split) <;> rfl

theorem blockCursor (s : Pool V) (r : Meta V × Option V) : (block s r).next = s.next := by
  unfold block record
  split <;> rfl

variable [DecidableEq V]

theorem syncCursor (c : Codes V) (s : Pool V) (a : Answer V) (op : SyncOp) :
    (sync c s a op).next = s.next := by
  cases op with
  | TaskJoin | TaskDetach =>
    simp only [sync,joinOrDetach]
    (repeat' split) <;> rfl
  | TaskPark => exact blockCursor _ _
  | _ => simp only [sync]; first | rfl | split <;> rfl

theorem effectGrowth (c : Codes V) (s : Pool V) (a : Answer V) (op : Op) :
    Growth op s.next (effect c s a op).next := by
  cases op with
  | spawn fid =>
    simp only [effect,spawn]
    split
    · exact .inr ⟨rfl,fid,rfl⟩
    · exact .inl rfl
  | sync o => exact .inl (syncCursor c s a o)
  | sleep => exact .inl (blockCursor _ _)
  | enterLock => simp only [effect]; split <;> exact .inl rfl
  | _ => exact .inl rfl

theorem growth (c : Codes V) (s : Pool V) (a : Answer V) (op : Op)
    (status : Raw.Status) (mark : Raw.Mark) :
    Growth op s.next (transit c s a op status mark).next := by
  cases status with
  | abort => exact .inl rfl
  | returned => exact .inl (finishCursor s a.value)
  | running => exact effectGrowth c s a op
  | switched =>
    let t := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    change Growth op s.next (switchOut c t).next
    rw [switchCursor]
    unfold t
    cases mark with
    | wait => exact .inl rfl
    | ret => exact .inl (unlockCursor s a.value)
    | _ => exact effectGrowth c s a op

#print axioms finishCursor
#print axioms syncCursor
#print axioms effectGrowth
#print axioms growth
end Makoto.S1.Cooperative.Network.Registry.Simulation
