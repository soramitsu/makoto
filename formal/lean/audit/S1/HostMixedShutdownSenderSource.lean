import HostMixedShutdownSenderContext

/-! Bind the sender ticket to the same decoded program as the
    caller. The callable signature and the signed connection number
    follow from the checked declaration and current worker. -/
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
variable {bs : List UInt8}

def check (p : Schema.Program) :=
  p.fns[5]?.any fun f => function p f && Worker.reportOK p f

theorem source (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (verified : EchoSend.verify bs = true) (checked : check p = true)
    (slot : p.fns[5]? = some sender) :
    function p sender = true ∧ Worker.reportOK p sender = true ∧
      ∃ code, sender.body = some code ∧ EchoSend.Guarantee p sender (Repeat.duration code + 1) := by
  obtain ⟨target,f,code,_,repr,cert,_,guarantee⟩ := EchoSend.total verified
  cases (same target).mp ((repr target).mpr rfl)
  cases Option.some.inj (slot.symm.trans cert.fn)
  simp only [check,slot,Option.any_some,Bool.and_eq_true] at checked
  exact ⟨checked.1,checked.2,code,cert.body,guarantee⟩

theorem signed (who : EchoReceive.Caller p g h)
    (input : EchoFrameCall.Start s conn xs n acc) (choice : EchoFrameCall.Decision s t xs n k)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true) :
    Raw.Data.inRange .I64 conn = true := by
  have ok := (Bool.and_eq_true_iff.mp ready).2
  simp only [eng,HostLive.Machine.engine,data,HostLive.Machine.put,Calls.shape,Calls.State.acts,
    List.all_cons,who.active,who.fn,Bool.and_eq_true] at ok
  have types := who.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at types
  have fd : EchoReceive.localType g 0 (.Int .I64) = true := types.1.1.1.1.1.1.1.2
  obtain ⟨d,decl,valid⟩ := (Option.any_eq_true ..).mp fd
  have ty := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
  have shape := ok.1
  simp only [typed,Bool.and_eq_true,Raw.Full.Static.zipAll] at shape
  have number := shape.2 0 _ _ ((choice.keepOld 0 (by decide)).trans input.socket) decl
  rw [ty] at number
  change (true && Raw.Data.inRange .I64 conn) = true at number
  exact (Bool.and_eq_true_iff.mp number).2

#print axioms source
#print axioms signed
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
