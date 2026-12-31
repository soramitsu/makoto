import HostMixedShutdownWritebackTypes

/-! Ordinary caller steps preserve stack alignment. The post-send
    service is well typed at the precise returned cursor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}
variable {before after : Raw.Spine Raw.Window} {tick : Nat}

theorem activeType (who : EchoReceive.Caller p g h)
    (ready : alignedService p g worker (EchoStart.cursor saved j before) (data h s w) = true) :
    typed p g s = true := by
  simp only [alignedService,data,HostLive.Machine.put,eng,HostLive.Machine.engine,
    Calls.shape,Calls.State.acts,List.all_cons,who.active,who.fn,Bool.and_eq_true] at ready
  exact ready.2.1

theorem during (who : EchoReceive.Caller p g h)
    (ready : alignedService p g worker (EchoStart.cursor saved j before) (data h s w) = true)
    (fit : typed p g t = true) :
    alignedService p g worker (EchoStart.cursor saved tick after) (data h t z) = true := by
  simp only [alignedService,aligned,EchoStart.cursor,data,HostLive.Machine.put,eng,
    HostLive.Machine.engine,Calls.shape,Calls.State.acts,List.all_cons,who.active,who.fn,
    Bool.and_eq_true] at ready ⊢
  exact ⟨ready.1,fit,ready.2.2⟩

theorem Receipt.alignedReturn
    (receipt : Receipt p sender h conn xs n k acc t w z sent record)
    (who : EchoReceive.Caller p g h) (fn : p.fns[5]? = some sender)
    (ok : check p = true) (types : writeTypes p = true)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true) :
    alignedService p g worker (returned saved body inner tick)
      (data h (EchoFrameCall.restored t record sent) z) = true :=
  during who ready (receipt.typedReturn who.fn fn ok types (activeType who ready))

#print axioms activeType
#print axioms during
#print axioms Receipt.alignedReturn
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
