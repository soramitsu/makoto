import HostMixedShutdownWorkerScannerControl

/-! The call instruction switches to parser function 20. Keep the
    service cursor and closure under it with the two external handles. -/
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


namespace Scan
open EchoFrameCall (headState awaitFrame checkOp frameOp)
open EchoStart (cursor)
variable {code : Raw.Block}

theorem call (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : frame.body = some code) (d : Child.Dispatch p g body z b duo x y q w)
    (eff : Data p g w x inner t) (read : Read w x y t)
    (room : 27 ≤ b.steps) (depth : 2 < b.depth) :
    let r := frameState w x body inner frame code t
    Segment p g b 1 (cursor w.ctrl.saved 26 (waiting body inner 1)) (after w x (lent w x t))
      r.active.ctrl r.active.data.host := by
  obtain ⟨_,op⟩ := indexed (j := 25) (kind := frameOp) point (by decide : 1 < 9) rfl
  have space : 0 < w.data.host.calls.room := by rw [d.space];omega
  have one : w.ctrl.saved.length = 1 := by
    obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
    rw [ctrl]
    rfl
  intro r
  apply step (a := {}) (h.during eff.typedLoan _ _) (by change 26 < b.steps;omega)
  · simp only [cursor,waiting,Raw.Full.place,Raw.machine,Raw.advance,op]
    exact (by decide : 25 < (47 : Nat))
  · have slice : Raw.Full.view (lent w x t) EchoFrameCall.loan true =
        some (EchoParse.input ((prefixBytes w x).take (used w x))) := by
      rw [List.take_of_length_le (Nat.le_of_eq read.bytes.1)]
      exact read.bytes.2.2.2.2
    simp only [cursor,waiting,effectAt,Raw.machine,Raw.advance,op,Option.map_some]
    exact EchoFrameCall.frameStep h.who space point.call.access.frameFn point.call.access.frameInfo slice
  simp only [cursor,waiting,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,op,Option.map_some,
    Raw.fetch,Bool.and_false,Bool.false_eq_true,ite_false,Raw.plan,frameOp,Raw.invoke,
    point.call.access.frameFn,fn,Raw.act,one,show ¬ 27 > b.steps by omega,
    show ¬ 2 ≥ b.depth by omega]
  exact ⟨trivial,rfl⟩

theorem descend (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : frame.body = some code) (d : Child.Dispatch p g body z b duo x y q w)
    (check : types p = true) (read : Read w x y t) (startAt : typed p g t = true)
    (room : 27 ≤ b.steps) (depth : 2 < b.depth) :
    let r := frameState w x body inner frame code t
    ParserEntry p b w x y body frame inner code t r ∧ typed p g (lent w x t) = true ∧
    Segment p g b 7 (opened w body x t).ctrl (after w x t) r.active.ctrl r.active.data.host := by
  have space : 0 < w.data.host.calls.room := by rw [d.space];omega
  have eff := data h point check read startAt space
  exact ⟨SharedEntry.layout point d fn read depth,eff.typedLoan,
    (entered h point eff startAt (by omega)).chain (call h point fn d eff read room depth)⟩

#print axioms call
#print axioms descend
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
