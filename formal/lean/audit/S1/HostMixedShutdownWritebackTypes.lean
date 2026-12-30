import HostMixedShutdownSenderComplete

/-! Restore the two typed worker slots from the real mutable
    report and returned count. Re-check the declaration of each
    writeback slot before the remaining worker instructions. -/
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

def writeTypes (p : Schema.Program) :=
  p.fns[7]?.any fun g =>
    EchoReceive.localType g 26 (.Struct 0) && EchoReceive.localType g 27 (.Int .Usize) &&
    EchoReceive.localType g 28 (.Int .Usize) && EchoReceive.localType g 29 (.Int .U64) &&
    EchoReceive.localType g 30 (.Int .U64) && EchoReceive.localType g 31 .Bool &&
    EchoReceive.localType g 32 (.Int .Usize)

theorem Receipt.fitsReport
    (receipt : Receipt p sender h conn xs n k acc t w z sent record)
    (fn : p.fns[5]? = some sender) (ok : Worker.reportOK p sender = true) :
    fits p true 64 (.Struct 0) record = true := by
  obtain ⟨_,_,_,_,out,_,_,ran,_,_,_,_,_,_,here,_⟩ := receipt.history
  obtain ⟨changed,field⟩ := Worker.reportSignature ok
  obtain ⟨_,_,_,r,d,atSlot,_,decl,has⟩ := ReturnSlots.returned fn ran changed
  cases Option.some.inj (here.symm.trans atSlot)
  rw [field d decl] at has
  have small : Static.bounded p 64 (.Struct 0) = true := by
    have layout := ok
    simp only [Worker.reportOK,EchoSend.check,Bool.and_eq_true] at layout
    have valid : EchoSend.progress p = true := layout.1.1.1.1
    unfold EchoSend.progress at valid
    split at valid <;> try contradiction
    rename_i shape
    rw [Static.bounded,shape]
    rfl
  exact Static.hasFits small (Static.widen has)

theorem Receipt.typedReturn
    (receipt : Receipt p sender h conn xs n k acc t w z sent record)
    (worker : p.fns[7]? = some g) (fn : p.fns[5]? = some sender)
    (ok : check p = true) (types : writeTypes p = true) (start : typed p g t = true) :
    typed p g (EchoFrameCall.restored t record sent) = true := by
  simp only [check,fn,Option.any_some,Bool.and_eq_true] at ok
  simp only [writeTypes,worker,Option.any_some,Bool.and_eq_true] at types
  obtain ⟨⟨⟨⟨⟨⟨report,count⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := types
  have restored := localWrite (cleared start) report (receipt.fitsReport fn ok.2)
  have bound := receipt.next.bound
  have inside := receipt.next.inside
  have sent := receipt.bound
  exact localWrite restored count (Static.hasFits (by rfl) (.number (EchoReceive.extent (by omega))))

#print axioms Receipt.fitsReport
#print axioms Receipt.typedReturn
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
