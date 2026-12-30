import HostRegistryRetain

/-! Identify the old slots and the newly granted slot separately.
    A return, unlock or pre-lock switch cannot allocate a task. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}

variable {i : Nat} [DecidableEq V]

theorem effectSlots (ok : Valid P s) (c : Codes V) (a : Answer V) (op : Op) :
    Valid (fun _ => True) (effect c s a op) :=
  localEffect ok c a op (fun _ _ _ => trivial) (fun _ _ _ => trivial)

theorem survives (ok : Valid P s) (c : Codes V) (a : Answer V) (op : Op)
    (status : Raw.Status) (mark : Raw.Mark) (h : Present s i)
    (keep : status = .returned → i ≠ s.current.id)
    (live : (transit c s a op status mark).stop = .live) :
    Present (transit c s a op status mark) i := by
  cases status with
  | abort => contradiction
  | returned => exact workerReturn h (keep rfl) _ live
  | running => exact effectPresent ok h c a op
  | switched =>
    let t := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    change (switchOut c t).stop = .live at live
    unfold t at live
    cases mark with
    | wait => exact switchPresent ok h live
    | ret => exact switchPresent (unlocked ok _) (afterUnlock h _) live
    | _ => exact switchPresent (effectSlots ok c a op) (effectPresent ok h c a op) live

theorem birth (ok : Valid P s) (c : Codes V) (a : Answer V) (fid : Nat)
    (status : Raw.Status) (mark : Raw.Mark)
    (paid : (transit c s a (.spawn fid) status mark).next ≠ s.next)
    (live : (transit c s a (.spawn fid) status mark).stop = .live) :
    Present (transit c s a (.spawn fid) status mark) s.next := by
  cases status with
  | abort => contradiction
  | returned =>
    simp only [transit,finish] at paid
    split at paid
    · exact (paid rfl).elim
    · rw [cursor] at paid
      (repeat' split at paid) <;> exact (paid rfl).elim
  | running => exact spawnNew _ paid
  | switched =>
    let t := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => spawn s a.allocation
    change (switchOut c t).next ≠ s.next at paid
    change (switchOut c t).stop = .live at live
    rw [switchCursor] at paid
    unfold t at paid live
    cases mark with
    | wait => exact (paid rfl).elim
    | ret =>
      change (unlock s a.value).next ≠ s.next at paid
      unfold unlock at paid
      (repeat' split at paid) <;> exact (paid rfl).elim
    | _ => exact switchPresent (effectSlots ok c a (.spawn fid)) (spawnNew _ paid) live

#print axioms effectSlots
#print axioms survives
#print axioms birth
end Makoto.S1.Cooperative.Network.Registry
