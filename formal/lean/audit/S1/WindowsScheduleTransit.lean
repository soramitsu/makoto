import WindowsScheduleChoices

/-! Only scheduling consults the random seed. Ordinary operations commute
    with clearing it. Returns and voluntary switches enumerate the next
    tasks after the same changes to cells, waits, logs and the queue. -/
namespace Makoto.S1.Cooperative.Network.Explore
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {V : Type}

private theorem resetJoin (s : Pool V) (i : Nat) (join : Bool) :
    reset (joinOrDetach s i join) = joinOrDetach (reset s) i join := by
  simp only [reset,joinOrDetach]
  repeat' split
  all_goals rfl

private theorem resetBlock (s : Pool V) (r : Meta V × Option V) :
    reset (block s r) = block (reset s) r := by
  cases r with
  | mk m v => cases v <;> rfl

private theorem resetUnlock (s : Pool V) (v : V) :
    reset (unlock s v) = unlock (reset s) v := by
  simp only [reset,unlock]
  repeat' split
  all_goals rfl

variable [DecidableEq V]

private theorem resetSync (c : Codes V) (s : Pool V) (a : Answer V) (op : SyncOp) :
    reset (sync c s a op) = sync c (reset s) a op := by
  cases op <;> simp only [sync]
  all_goals first | rfl | exact resetJoin _ _ _ | exact resetBlock _ _ | skip
  all_goals simp only [reset]
  all_goals split <;> rfl

private theorem resetEffect (c : Codes V) (s : Pool V) (a : Answer V) (op : Op) :
    reset (effect c s a op) = effect c (reset s) a op := by
  cases op with
  | ordinary | steady => rfl
  | sleep => exact resetBlock _ _
  | sync op => exact resetSync c s a op
  | spawn =>
    have eq : liveOthers (reset s) = liveOthers s := rfl
    simp only [effect,spawn,eq]
    split <;> rfl
  | enterLock =>
    simp only [effect,reset]
    split <;> rfl

private def onReturn (c : Codes V) (s : Pool V) (v : V) : List (Pool V) :=
  if s.current.id = 1 then [{s with stop := .returned v,rest := []}] else
  let done := {s.current with result := some v}
  let waiting := s.rest.find? fun t => t.status.wait == .join s.current.id
  schedules c (match waiting with
    | some j => replace s j.status.id (fun m => m.woken v)
    | none => if s.current.detached then s else save s done)

private def beforeSwitch (c : Codes V) (s : Pool V) (a : Answer V) (op : Op) :
    Raw.Mark → Pool V
  | .wait => s
  | .ret => unlock s a.value
  | _ => effect c s a op

private def onSwitch (c : Codes V) (t : Pool V) : List (Pool V) :=
  match t.stop with
  | .live => schedules c (save t t.current)
  | _ => [t]

def moves (c : Codes V) (s : Pool V) (a : Answer V) (op : Op)
    (status : Raw.Status) (mark : Raw.Mark) : List (Pool V) :=
  match status with
  | .abort why => [{s with stop := .fault why}]
  | .returned => onReturn c s a.value
  | .running => [effect c s a op]
  | .switched => onSwitch c (beforeSwitch c s a op mark)

omit [DecidableEq V] in
private theorem return_mem (c : Codes V) (s : Pool V) (v : V) :
    reset (finish c s v) ∈ onReturn c (reset s) v := by
  simp only [finish,onReturn,show (reset s).current = s.current from rfl,
    show (reset s).rest = s.rest from rfl]
  split
  · exact List.mem_cons_self
  cases s.rest.find? (fun t => t.status.wait == .join s.current.id) with
  | some j => exact schedule_mem c (replace s j.status.id (fun m => m.woken v))
  | none =>
    dsimp only
    split
    · exact schedule_mem c s
    · exact schedule_mem c (save s {s.current with result := some v})

omit [DecidableEq V] in
private theorem switch_mem (c : Codes V) (t : Pool V) :
    reset (match t.stop with
      | .live => schedule c (save t t.current)
      | _ => t) ∈ onSwitch c (reset t) := by
  simp only [onSwitch,show (reset t).stop = t.stop from rfl]
  cases t.stop
  · exact schedule_mem c (save t t.current)
  all_goals exact List.mem_cons_self

theorem transit_mem (c : Codes V) (s : Pool V) (a : Answer V) (op : Op)
    (status : Raw.Status) (mark : Raw.Mark) :
    reset (transit c s a op status mark) ∈ moves c (reset s) a op status mark := by
  cases status with
  | abort => exact List.mem_cons_self
  | returned => exact return_mem c s a.value
  | running =>
    simp only [transit,moves,resetEffect]
    exact List.mem_cons_self
  | switched =>
    have same : beforeSwitch c (reset s) a op mark = reset (beforeSwitch c s a op mark) := by
      cases mark <;> first | rfl | exact (resetUnlock _ _).symm | exact (resetEffect c s a op).symm
    rw [moves,same]
    exact switch_mem c (beforeSwitch c s a op mark)

#print axioms transit_mem
end Makoto.S1.Cooperative.Network.Explore
