import HostMixedShutdownWorkerCloseReady

/-! Release both handles, restore the captured caller, then return from
    that caller. Account for the extra unpark tick when a parent waits. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


namespace Finish
open EchoStart (cursor)
variable {tick : Nat}


theorem ending [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (live : EchoClose.Live t x y) (depth : 1 < b.depth)
    (ok : Terminal.Ready p b (counterAt w x body t tick) g body.code loc y) :
    (Terminal.ending p b (counterAt w x body t tick) g body.code (decide (y ≠ 0)).toNat).isSome =
      true := by
  let e := counterAt w x body t tick
  let n := (decide (y ≠ 0)).toNat
  let k := e.after.ticks+5+n
  have room : e.after.ticks+7+n ≤ b.steps := ok.room
  obtain ⟨_,args,a,c,_,_,_,frame,_,_⟩ := call.carried.controls
  have saved : w.ctrl.saved = [EchoClosure.caller args a c 1] := by rw [frame]; rfl
  have erased := WorkerTurn.cleared (q := e.before) sites call.carried.held.2
  have back := ok.returns (old := 0) (by decide) k
  have shape : alignedService p g b (atChoice w body loc (decide (y ≠ 0)))
      (returned w t x y 0) = true :=
    serviceShape (t := t) call sites depth _ (ok.fields (old := 0) (by decide)).2.2 _ _
  have pop := serviceReturn call sites live shape depth k (by unfold k; omega) saved
  have done := closureReturn (t := t) (old := 0) call worker depth args a c (k+1)
    (by unfold k; omega)
  have cast : run p g b 1 (Terminal.atPC e body.code 12 k) (Terminal.state e) =
      some (⟨EchoClosure.caller args a c 1,[],k+1⟩,restored w t b x y 0) := back.symm.trans pop
  have stamp : k+1+1 = e.after.ticks+7+n := by unfold k; omega
  change (Terminal.ending p b e g body.code n).isSome = true
  unfold k at cast done stamp
  simp only [Terminal.ending,erased,Option.bind_eq_bind,Option.bind_some,Option.isNone_none,
    Bool.and_self,guard,ite_true,pure,cast,done,stamp,beq_self_eq_true,Option.isSome_some]

#print axioms ending
end Finish
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
