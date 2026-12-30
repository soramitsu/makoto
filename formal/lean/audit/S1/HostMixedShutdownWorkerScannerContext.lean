import HostMixedShutdownWorkerScannerReference

/-! Fit the parser into the typed call stack established by the
    original grant. The service and closure are kept below the loan. -/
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

def context (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (t : Store) : Nested.Context :=
  ⟨w.data.host.calls.room-1,Positive.pending body inner,w.ctrl.saved,
    {w.data.host.calls.live with store := lent w x t},w.data.host.calls.saved,
    w.data.host.calls.input,Host.charge (request x).call.op w.data.host.world,
    Machine.tail w.data.host.tape⟩

theorem safe (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (d : Child.Dispatch p g body z b duo x y q w) (fit : typed p g (lent w x t) = true)
    (depth : 2 < b.depth) : Nested.Safe p g frame b (context w x body inner t) := by
  intro c s actor unlock valid
  obtain ⟨_,_,_,_,idx,_,_,saved,_⟩ := d.controls
  have ok := d.typed.2
  have room : b.depth-2-1+2+1 = b.depth := by omega
  simp only [Calls.shape,Calls.State.acts,d.service,d.suspended,d.caller,point.worker.receive.worker,
    idx,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at ok
  simp only [alignedService,aligned,context,Nested.real,Nested.Lift.embed,Nested.active,Nested.stack,
    eng,HostLive.Machine.engine,Calls.shape,Calls.State.acts,d.service,d.suspended,d.caller,
    point.worker.receive.worker,point.call.access.frameFn,idx,List.all_cons,List.all_nil,fit,ok.2,
    saved,Child.after,EchoClosure.caller,Calls.State.depth,d.space,List.length_cons,List.length_nil,
    room,actor,unlock,valid,beq_self_eq_true,Bool.and_true]
  <;> rfl

theorem resume (d : Child.Dispatch p g body z b duo x y q w) (read : Read w x y t) :
    Calls.resume (context w x body inner t).worker (some 22) []
      (number (parsedSize w x) .Usize) = some (workerStore w x t) := by
  have views : w.data.host.calls.live.views = [] := by rw [d.service]
  have clear : EchoFrameCall.Clear (awaitFrame t (used w x)) := by
    simpa only [Nat.zero_add,used] using read.start.lent.1
  simp [context,lent,workerStore,EchoFrameCall.returned,Calls.resume,Calls.restore,Calls.result,
    views,guard,clear.set (by decide : 22 ≤ 32) (EchoReceive.numberLive ..)]

#print axioms safe
#print axioms resume
end Scan
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
