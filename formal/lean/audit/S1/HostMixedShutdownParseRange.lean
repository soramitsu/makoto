import HostMixedShutdownWritebackStep
import HostMixedShutdownFrameSamples

/-! Pay the worker's range instruction on the actual initialized
    suffix. Both tickets are typed, and measure the same input bytes
    that the parser will borrow. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Parse
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller Recorded)
open Raw (erase machine)
open EchoStart (cursor)
open EchoFrameCall (headState checkOp awaitFrame frameOp)
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g frame sender : Func} {b : Raw.Budget}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w : IOState emptyObs}
    {code : Raw.Block} {sp : Span} {sites : EchoFrameCall.Spans}
    {view : Watch} {bs : List UInt8}

theorem measure (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (locs : Scan.types p = true)
    (input : EchoFrameCall.Start s conn xs n acc)
    (ready : alignedService p g b (EchoStart.cursor saved j (Scan.waiting body inner 0))
        (data h (headState s n) w) = true)
    (paid : Credit p b (EchoStart.cursor saved j (Scan.waiting body inner 0)) view) :
    let d := EchoStart.cursor saved (j+1) (Scan.waiting body inner 1)
    let m := data h (awaitFrame s n) w
    Passage p g b (EchoStart.cursor saved j (Scan.waiting body inner 0))
      (data h (headState s n) w) d m ∧ alignedService p g b d m = true ∧ Credit p b d view := by
  obtain ⟨_,op⟩ := Scan.indexed (j := 24) (kind := checkOp) point (by decide : 0 < 9) rfl
  have clear : EchoFrameCall.Clear (headState s n) := input.toSlots.put _ (EchoReceive.bitFree ..)
  have extent : (headState s n).locals[5]? = some (number n .Usize) :=
    (EchoReceive.putOther (by decide : 19 ≠ 5)).trans input.used
  have arr : (headState s n).locals[4]? = some (EchoParse.input xs) :=
    (EchoReceive.putOther (by decide : 19 ≠ 4)).trans input.array
  simp only [Scan.types,who.fn,Option.any_some,Bool.and_eq_true] at locs
  have lo := localWrite (v := number 0 .Usize) (activeType who ready) locs.1.2
    (Static.hasFits (by rfl) (.number (by decide)))
  have hi := localWrite (v := number n .Usize) lo locs.2
    (Static.hasFits (by rfl) (.number (EchoReceive.extent input.ready.fits)))
  have measured : Machine.perform p (data h (headState s n) w) checkOp =
      .ok {data := data h (awaitFrame s n) w} :=
    EchoFrameCall.rangeStep who clear point.call.access.low point.call.access.high extent arr input.ready
  obtain ⟨path,left⟩ := paid.regular op (by decide) ready measured rfl
  exact ⟨path,during who ready hi,left⟩

#print axioms measure
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Parse
