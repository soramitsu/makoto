import HostMixedShutdownSenderLoopSamples

/-! A paid service reaches the next instruction with the receipt
    matching its real host tape. The decoded sender's own guarded
    writes discharge the elapsed-time obligation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {view next first : Watch}
    {initial : Config} {before : Mem} {credit : Raw.EchoBudget.Tokens}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}
variable {bs : List UInt8}

theorem complete [Meaning] (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (verified : EchoSend.verify bs = true) (checked : check p = true)
    (flow : Raw.EchoBudget.Guards.SendLoop.valid p = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (input : EchoFrameCall.Start s conn xs n acc) (choice : EchoFrameCall.Decision s t xs n k)
    (positive : 0 < k) (inside : k ≤ n)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true)
    (paid : Credit p worker (cursor saved body inner j) view) :
    ∃ z sent record tick, Receipt p sender h conn xs n k acc t w z sent record ∧
      j+1 < tick ∧ tick ≤ worker.steps ∧
      Passage p g worker (cursor saved body inner j) (data h t w)
        (returned saved body inner tick) (data h (EchoFrameCall.restored t record sent) z) ∧
      Credit p worker (returned saved body inner tick) view := by
  apply funded same verified checked point who room input choice positive inside ready paid
  intro code fn
  exact Raw.EchoBudget.Guards.SendLoop.samples flow point.call.access.sendFn fn
    (Nat.le_trans inside input.ready.fits)

#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
