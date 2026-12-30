import HostWorkerSharedExit

/-! Execute the checked continuous worker suffix, once without a
    waiter and once with notification, through the final return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

theorem announced [Meaning] (call : Transfer p f g decl body b duo x 1 z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x 1)
    (accepted : EchoClose.accepts p = true) (range : Raw.Data.inRange .U64 old = true)
    (typedAt : typed p g (EchoClose.saved t (second w x).status) = true)
    (depth : 1 < b.depth) (room : 28 ≤ b.steps) :
    ∃ last : Raw.Frame Raw.Window, last.fid = 14 ∧
      Signal.finish p b (resumed w body x t old) = some ⟨last,[],28⟩ := by
  let k := resumed w body x t old
  obtain ⟨_,args,c,v,_,_,_,frame,_,_⟩ := call.carried.controls
  have saved : w.ctrl.saved = [EchoClosure.caller args c v 1] := by rw [frame]; rfl
  have posted := post call worker sites live accepted range typedAt depth (by omega)
  have shape := (choice call worker sites live range typedAt depth (by omega)).2
  have cleared : run p g b 1 (afterPost w body loc) (returned w t x 1 old) =
      some (dropAt w body 10 24,returned w t x 1 old) := clearBranch true shape
  have erased := WorkerTurn.cleared (q := k) sites call.carried.held.2
  have pair := dropPair (w := w) (b := b) sites 24 (by omega)
  have pop := serviceReturn call sites live shape depth 26 (by omega) saved
  have done := closureReturn (t := t) (old := old) call worker depth args c v 27 (by omega)
  refine ⟨EchoClosure.caller args c v 2,rfl,?_⟩
  change WorkerTurn.release g (resumed w body x t old).aux = _ at erased
  have stamp : (afterPost w body loc).ticks = 24 := rfl
  simp only [Signal.finish,posted,Signal.retire,sites.worker,Option.bind_eq_bind,
    Option.bind_some,cleared,erased,Option.isNone_none,Bool.and_self,guard,ite_true,pure,pair,
    Nat.reduceAdd,pop,done,stamp,beq_self_eq_true,decide_eq_true room]

theorem quiet [Meaning] (call : Transfer p f g decl body b duo x 0 z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x 0)
    (accepted : EchoClose.accepts p = true) (range : Raw.Data.inRange .U64 old = true)
    (typedAt : typed p g (EchoClose.saved t (second w x).status) = true)
    (depth : 1 < b.depth) (room : 27 ≤ b.steps) :
    ∃ last : Raw.Frame Raw.Window, last.fid = 14 ∧
      endAt p b (resumed w body x t old) = some ⟨last,[],27⟩ := by
  let k := resumed w body x t old
  obtain ⟨_,args,c,v,_,_,_,frame,_,_⟩ := call.carried.controls
  have saved : w.ctrl.saved = [EchoClosure.caller args c v 1] := by rw [frame]; rfl
  obtain ⟨first,shape⟩ := choice call worker sites live range typedAt depth (by omega)
  have cleared : run p g b 4 k.ctrl k.data.host =
      some (dropAt w body 10 23,returned w t x 0 old) :=
    runMore first (clearBranch false shape)
  have erased := WorkerTurn.cleared (q := k) sites call.carried.held.2
  have pair := dropPair (w := w) (b := b) sites 23 (by omega)
  have pop := serviceReturn call sites live shape depth 25 (by omega) saved
  have done := closureReturn (t := t) (old := old) call worker depth args c v 26 (by omega)
  have start := workerSite (w := w) (old := old) sites live
  change Raw.Full.place Raw.machine k.ctrl.live.stack = 53 ∧
    (store k).locals[3]? = some (number 0 .U64) at start
  have fid : k.ctrl.live.fid = 7 := rfl
  have ticks : k.ctrl.ticks = 20 := rfl
  refine ⟨EchoClosure.caller args c v 2,rfl,?_⟩
  change endAt p b k = _
  simp only [endAt,fid,start.1,start.2,accepted,sites.worker,Option.bind_eq_bind,
    Option.bind_some,cleared,erased,Bool.and_self,guard,ite_true,pure,pair,
    Nat.reduceAdd,pop,done,ticks,beq_self_eq_true,decide_eq_true room]

#print axioms announced
#print axioms quiet
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
