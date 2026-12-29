import HostCellRelayPartial

/-! Neither scheduler bound below requires a worker completion.
    The worker keeps its dispatch tick when a new tape and budget
    are installed. Both registered cells come from the checked grant. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open SharedHeap.Schedule
open Nested.After
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {name : Nat → Nat}
    {k : List (Raw.Frame Raw.Window)} {a v : Table} {q t : Start}

theorem Prepared.stable (h : Prepared p f k name b q t a v) (valid : Payloads a) :
    Stable p f k name b q t (left b a+2) a ∧ Stable p f k name b q t (left b a+1) v := by
  obtain ⟨w,live,ready⟩ := h.worker
  have owners : Aligned (Owners.view name) (book name a) a.tasks := by
    rw [book,live]
    exact h.initial
  have idx : 1 < a.tasks.next := Nat.lt_trans (by decide : 1 < 2) h.index
  obtain ⟨_,kept,_⟩ := retained h.change idx h.parent owners
  rw [h.other]
  refine ⟨⟨h.change,owners,h.index,h.vacant,.inl ⟨w,live,ready⟩,valid,.inl ⟨h.parent,rfl⟩⟩,
    h.change,kept,h.index,?_,.inl ⟨w,live,ready⟩,⟨valid.mutex,valid.counter⟩,.inr ⟨rfl,rfl⟩⟩
  intro i first second
  simp [Tasks.Pool.resume,Tasks.Table.put,first,h.vacant i first second]

theorem registered {bs : List UInt8} {chain : Mutex.Chain}
    (inspected : Decision.inspect bs = some (p,chain)) :
    Payloads (chain.finished grant) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨_,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound inspected
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  have arrived := (Mutex.Accept.scheduled (o := grant) input fn rfl rfl).approach
  obtain ⟨_,mu,atom,_⟩ := Mutex.contents chain grant (Mutex.joined arrived.joined)
  exact ⟨⟨0,0,mu,by decide⟩,0,atom,by decide⟩

theorem arbitraryTape {bs : List UInt8} {chain : Mutex.Chain}
    (inspected : Decision.inspect bs = some (p,chain)) (different : name 1 ≠ name 2) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept f body,
      Child.Dispatch p f body z root.budget cells 1 0 child w ∧
      let r := resultPool (incoming chain grant launch) z child true
      let q := Mutex.Accept.back z (some 2)
      let t := Choices.held z true accept
      let a := r.resume 2 14 w
      let v := (r.resume 1 10 t).resume 2 14 w
      Tasks.Reachable (PostCount.machine p) (.running chain.firstPool) (.running a) ∧
      Tasks.Reachable (PostCount.machine p) (.running chain.firstPool) (.running v) ∧
      ∀ total tape, let start := Continuous.beginWorker total w tape
        Stable p f w.ctrl.saved name total q t (total.steps-1+2) (a.resume 2 14 start) ∧
        Stable p f w.ctrl.saved name total q t (total.steps-1+1) (v.resume 2 14 start) := by
  obtain ⟨same,launch,z,child,w,accept,f,body,dispatch,first,second,ready⟩ :=
    fromBytes inspected different
  refine ⟨same,launch,z,child,w,accept,f,body,dispatch,first,second,?_⟩
  intro total tape start
  have atStart : start.ctrl.ticks = 1 := by
    obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := dispatch.controls
    change w.ctrl.ticks = 1
    rw [eq]; rfl
  have valid := registered inspected
  have pair := (ready total tape).stable ⟨valid.mutex,valid.counter⟩
  rw [← congrArg (fun j => total.steps - j) atStart]
  exact pair

#print axioms Prepared.stable
#print axioms registered
#print axioms arbitraryTape
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Schedule
