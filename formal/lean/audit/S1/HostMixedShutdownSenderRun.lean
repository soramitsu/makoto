import HostMixedShutdownSenderSource
import HostMixedShutdownSenderReturn

/-! Apply the released sender's total specification to the exact
    buffer, requested count, connection and original host tape.
    The standalone budget belongs to the specification. The worker
    keeps its own running clock. -/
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

structure Receipt (p : Schema.Program) (sender : Func) (h : Calls.State)
    (conn : Int) (xs : List Int) (n k acc : Nat) (t : Store)
    (w z : IOState emptyObs) (sent : Nat) (record : Raw.Full.Value) : Prop where
  history : ∃ base high,
    Worker.Progress p sender conn base emptyObs h.input ⟨high,1⟩ (10*high+4)
      w xs k z sent record
  bound : sent ≤ k
  next : EchoWriteback.Entry (EchoFrameCall.restored t record sent) xs n k sent acc
  socket : (EchoFrameCall.restored t record sent).locals[0]? = some (number conn .I64)
  report : (EchoFrameCall.restored t record sent).locals[26]? = some record
  acknowledged : (image record).children[1]? = some (.int sent)

theorem execute [base : Meaning] (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (verified : EchoSend.verify bs = true) (checked : check p = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (input : EchoFrameCall.Start s conn xs n acc) (choice : EchoFrameCall.Decision s t xs n k)
    (inside : k ≤ n)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true) :
    ∃ code z sent record, sender.body = some code ∧
      Receipt p sender h conn xs n k acc t w z sent record ∧
      let x := context saved body inner j h t
      Result p g worker x (entered x code) (sending h sender t conn xs k w)
        (data h (EchoFrameCall.restored t record sent) z) := by
  have fn := point.call.access.sendFn
  obtain ⟨ok,report,code,bodyAt,total⟩ := source same verified checked fn
  have width := signed who input choice ready
  let high := Repeat.duration code + 1
  have fits := input.ready.fits
  obtain ⟨z,sent,writes,pending⟩ := Worker.writes (b := ⟨high,1⟩) (fuel := 10*high+4)
    total width Nat.zero_lt_one (Nat.le_refl _) (Nat.le_refl _) base emptyObs h.input
    w xs k input.ready.bytes input.ready.sized (by omega)
  obtain ⟨record,progress,write,entry,socket,slot,ack⟩ :=
    Worker.restored fn report who input choice inside pending writes
  refine ⟨code,z,sent,record,bodyAt,⟨⟨base,high,progress⟩,pending,entry,socket,slot,ack⟩,?_⟩
  exact result fn bodyAt ok point.call.access.sendInfo room Nat.zero_lt_one ready progress write

#print axioms execute
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
