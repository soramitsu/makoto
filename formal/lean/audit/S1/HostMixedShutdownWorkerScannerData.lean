import HostMixedShutdownWorkerForwardScans
import HostWorkerSharedParserReturn

/-! The scanner tests the actual positive extent and writes two
    range tickets before loaning only the initialized prefix. -/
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

def types (p : Schema.Program) : Bool :=
  p.fns[7]?.any fun g => EchoReceive.localType g 19 .Bool &&
    EchoReceive.localType g 20 (.Int .Usize) && EchoReceive.localType g 21 (.Int .Usize)

def tested (w : Start) (x : Int) (t : Store) := headState t (used w x)
def lent (w : Start) (x : Int) (t : Store) := awaitFrame t (used w x)

structure Data (p : Schema.Program) (g : Func) (w : Start) (x : Int)
    (inner : EchoHandoff.Inner) (t : Store) : Prop where
  beginLoop : Machine.perform p (after w x t) inner.kind = .ok {data := after w x t}
  head : Machine.perform p (after w x t) (.Let 19 EchoFrameCall.headOp) =
    .ok {data := after w x (tested w x t)}
  guard : eng.branch (after w x (tested w x t)) (.Copy 19) =
    .ok {data := after w x (tested w x t),advice := {condition := true}}
  borrow : Machine.perform p (after w x (tested w x t)) checkOp = .ok {data := after w x (lent w x t)}
  typedHead : typed p g (tested w x t) = true
  typedLoan : typed p g (lent w x t) = true

theorem data (h : Layout p g body sp b x y w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (check : types p = true) (read : Read w x y t) (startAt : typed p g t = true)
    (room : 0 < w.data.host.calls.room) :
    Data p g w x inner t := by
  have who := h.who
  have input : EchoFrameCall.Start t x
      (EchoHandoff.received x (EchoStart.bytes 4096) 0 (reply w x)) (used w x) 0 := by
    simpa only [Nat.zero_add,used] using read.start
  obtain ⟨_,branch,_⟩ := point.launch who.active who.views read room
    (Host.charge (request x).call.op w.data.host.world) (Machine.tail w.data.host.tape)
  simp only [Nat.zero_add] at branch
  have first : Machine.perform p (after w x t) inner.kind = .ok {data := after w x t} := by
    simp only [EchoHandoff.Inner.kind,after,Machine.perform,Machine.marked,Bool.false_eq_true,if_false,
      Machine.put,Calls.perform,who.active,who.fn,must,bind,Except.bind,who.views,Calls.inside]
    simp [Raw.Full.perform,require,Machine.ordinary,pure,Except.pure]
  have clear : EchoFrameCall.Clear (tested w x t) := input.toSlots.put _ (EchoReceive.bitFree ..)
  have extent : (tested w x t).locals[5]? = some (number (used w x) .Usize) :=
    (EchoReceive.putOther (by decide : 19 ≠ 5)).trans input.used
  have arr : (tested w x t).locals[4]? = some (EchoParse.input
      (EchoHandoff.received x (EchoStart.bytes 4096) 0 (reply w x))) :=
    (EchoReceive.putOther (by decide : 19 ≠ 4)).trans input.array
  simp only [types,who.fn,Option.any_some,Bool.and_eq_true] at check
  have ok : typed p g (tested w x t) = true :=
    localWrite startAt check.1.1 (Static.hasFits (by rfl) .bit)
  have lo := localWrite (v := number 0 .Usize) ok check.1.2
    (Static.hasFits (by rfl) (.number (by decide)))
  have hi := localWrite (v := number (used w x) .Usize) lo check.2
    (Static.hasFits (by rfl) (.number (EchoReceive.extent input.ready.fits)))
  exact ⟨first,(EchoFrameCall.beginHead who input.toSlots input.used).1,branch,
    EchoFrameCall.rangeStep who clear point.call.access.low point.call.access.high extent arr input.ready,
    ok,hi⟩

#print axioms data
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
