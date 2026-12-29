import HostCellRelayFrame
import HostCellContinuousStep

/-! Ordinary host execution cannot consume an external handle.
    The shared type permits only a hole in ordinary memory. A Drop
    there would require a live ordinary value. The table therefore
    survives each checked run, including nested calls and returns. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay
open Schema Raw.Full SharedCells
open Mutex.Accept
open Mutex.Accept.WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {n i id : Nat} {s : Store} {h : Handle}
    {b : Raw.Budget} {t : FixedSlots.Table Handle} {keep : List (Raw.Frame Raw.Window)}
    {c y : Config} {m u : Mem}

private theorem emptyOnly {d : Schema.Ty} {v : Raw.Full.Value}
    (shared : FixedSlots.external d = true) (fit : fits p true 64 d v = true) :
    v = Raw.Full.empty := by
  unfold FixedSlots.external at shared
  split at shared <;> try contradiction
  all_goals
    obtain ⟨k,children⟩ := v
    cases k <;> cases children <;> first | rfl | contradiction | rename_i tail; cases tail <;> contradiction

theorem emptyAt (shape : typed p f s = true) (live : i ∈ FixedSlots.roots f) :
    s.locals[i]? = some Raw.Full.empty := by
  obtain ⟨⟨d,k⟩,inside,ok⟩ := List.mem_filterMap.mp live
  have loc : f.locals[k]? = some d := List.mem_zipIdx_iff_getElem?.mp inside
  change (if FixedSlots.external d.ty then some k else none) = some i at ok
  split at ok <;> try contradiction
  rename_i fixed
  obtain rfl := Option.some.inj ok
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at shape
  have room := (List.getElem?_eq_some_iff.mp loc).choose
  have bound : k < s.locals.length := by omega
  rw [List.getElem?_eq_getElem bound]
  exact congrArg some (emptyOnly fixed (shape.2 _ _ _ (List.getElem?_eq_getElem bound) loc))

theorem remainingEmpty (fn : p.fns[id]? = some f) (same : c.live.fid = id)
    (sync : Continuous.aligned b c m = true)
    (shape : Continuous.eng.shape p g m = true) (live : i ∈ FixedSlots.roots f) :
    m.calls.live.store.locals[i]? = some Raw.Full.empty := by
  have atF := (Continuous.active sync).current.symm.trans same
  change Calls.shape p m.calls = true at shape
  simp only [Calls.shape,Calls.State.acts,List.all_cons,atF,fn,Bool.and_eq_true] at shape
  exact emptyAt shape.1 live

private theorem missingDrop {d : Raw.Full.Reply Mem Raw.Full.Value}
    (missing : m.calls.live.store.locals[i]? = some Raw.Full.empty)
    (ran : HostLive.Machine.perform p m (.Drop ⟨i,[]⟩) = .ok d) : False := by
  change HostLive.Machine.ordinary m (Calls.perform p m.calls (.Drop ⟨i,[]⟩)) = _ at ran
  cases actual : Calls.perform p m.calls (.Drop ⟨i,[]⟩) with
  | error => rw [actual] at ran; contradiction
  | ok d =>
    simp only [Calls.perform,Calls.inside,bindOk,mustOk,reqOk,pureOk,Raw.Full.perform] at actual
    obtain ⟨_,_,_,_,_,drop,_⟩ := actual
    simp only [dropAt,locate,missing,resolve,Raw.Full.get,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Option.bind_eq_some_iff,Calls.guarded] at drop
    obtain ⟨_,⟨_,bad,_⟩,_⟩ := drop
    simp [Raw.Full.empty,Value.live,Value.every,filled] at bad

theorem noPending {d : Raw.Full.Reply Mem Raw.Full.Value}
    (fn : p.fns[id]? = some f) (same : c.live.fid = id)
    (sync : Continuous.aligned b c m = true)
    (shape : Continuous.eng.shape p g m = true)
    (effect : effectAt Raw.machine Continuous.eng p g m c.live.stack = .ok d) :
    FixedSlots.pending f c.live.stack = none := by
  cases top : c.live.stack with
  | nil => rfl
  | cons x k =>
    cases x with
    | loop => rfl
    | block w =>
      simp only [FixedSlots.pending]
      cases fetched : Raw.machine.fetch w with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [Option.bind_some,FixedSlots.dropping]
        rw [top,effectAt,fetched] at effect
        split <;> try rfl
        rename_i j atDrop
        split <;> try rfl
        rename_i live
        have mem := List.contains_iff_mem.mp live
        have hole := remainingEmpty fn same sync shape mem
        change HostLive.Machine.perform p m stmt.kind = _ at effect
        rw [atDrop] at effect
        change HostLive.Machine.perform p m (.Drop ⟨j,[]⟩) = _ at effect
        exact (missingDrop hole effect).elim

theorem along (fn : p.fns[id]? = some f) (held : t i = some h)
    (watch : Watching p f id keep t c) (ran : Continuous.run p g b n c m = some (y,u)) :
    Watching p f id keep t y := by
  induction n generalizing c m with
  | zero =>
    rw [Continuous.run] at ran
    split at ran <;> try contradiction
    cases ran
    exact watch
  | succ n ih =>
    rw [Continuous.run] at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ran
    obtain ⟨_,⟨⟨entry,shape⟩,_⟩,step⟩ := ran
    split at step <;> try contradiction
    rename_i s a effect
    split at step <;> try contradiction
    rename_i running
    exact ih (watch.continues held (fun same => noPending fn same entry shape effect) running) step

#print axioms emptyAt
#print axioms remainingEmpty
#print axioms noPending
#print axioms along
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay
