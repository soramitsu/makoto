import HostMixedShutdownWritebackBranch

/-! Both choices follow from the sender receipt on its own tape.
    On short writes the lock sees the bytes actually sent.
    The complete path keeps its measured frame for the shift. -/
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
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {view next first : Watch}
    {initial : Config} {before : Mem} {credit : Raw.EchoBudget.Tokens}
open EchoReceive (put putOther)
open EchoWriteback (Entry Counted Slots atSlot)
open Nested.After (fetched)
variable {shift : Func} {start leave : Span}
variable {tick : Nat}

theorem Receipt.dispatch
    (receipt : Receipt p sender h conn xs n k acc t w z sent record)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (write : EchoWriteback.Site p g shift start leave)
    (who : EchoReceive.Caller p g h)
    (ok : check p = true) (types : writeTypes p = true)
    (ready : alignedService p g b (cursor saved body inner j) (data h t w) = true)
    (paid : Credit p b (returned saved body inner tick) view) :
    let s := EchoFrameCall.restored t record sent
    ∃ d out, EchoWriteback.Counted s out xs n k sent acc ∧
      Passage p g b (returned saved body inner tick) (data h s z) d (data h out z) ∧
      Dest b p g saved body inner (tick+5) k sent view d (data h out z) := by
  have line := Nested.After.source point write
  have fit := receipt.alignedReturn (tick := tick) who point.call.access.sendFn ok types ready
  obtain ⟨_,info,ran,aligned,rest⟩ := count line point who write.access types receipt.next fit paid
  obtain ⟨d,out,next,ending,goal⟩ := info.route line point who write.access receipt.next aligned rest
  exact ⟨d,out,next,ran.chain ending,goal⟩

def Slide.check (p : Schema.Program) :=
  p.fns[6]?.any fun f => f.intrinsic.isNone && Calls.signature f

theorem Slide.accepted (ok : Slide.check p = true) (slot : p.fns[6]? = some shift) :
    shift.intrinsic = none ∧ Calls.signature shift = true := by
  simpa only [Slide.check,slot,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none] using ok

#print axioms Receipt.dispatch
#print axioms Slide.accepted
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
