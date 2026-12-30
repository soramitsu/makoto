import HostMixedShutdownParseCall
import HostMixedShutdownParseCredit

/-! Replay the verified parser on the measured prefix. Guard
    observations rule out the short-clock end of the split, so
    execution reaches the caller with the original watch intact. -/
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

theorem replay (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (verified : EchoFrameInput.verified bs = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (input : EchoFrameCall.Start s conn xs n acc)
    (fn : frame.body = some code) (localOK : Parser.localBody p frame code = true)
    (ready : alignedService p g b (EchoStart.cursor saved j (Scan.waiting body inner 1))
      (data h (awaitFrame s n) w) = true) :
    let x := context saved body inner h (awaitFrame s n) w
    Scan.Nested.Result p g b x (entered j x code)
      (localData x frame xs n) (EchoFrameCall.returned s n (EchoBuffer.first xs n)) := by
  have small : (EchoBuffer.view xs n).length < 2^64 := by
    rw [input.ready.length]
    have := input.ready.fits
    omega
  have slot := point.call.access.frameFn
  have done := Scan.Nested.certifiedAt same verified slot fn localOK input.ready.prefix small
    (safe room who slot ready) (resume who input)
  simp only [Scan.Nested.shifted,Scan.Nested.Lift.embed,Parser.initial,Nat.zero_add] at done
  exact done

theorem complete (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (verified : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (locs : Scan.types p = true) (result : Scan.resultType p = true)
    (flow : Raw.EchoBudget.Guards.FrameLoop.valid p = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (input : EchoFrameCall.Start s conn xs n acc)
    (ready : alignedService p g b (EchoStart.cursor saved j (Scan.waiting body inner 0))
      (data h (headState s n) w) = true)
    (paid : Credit p b (EchoStart.cursor saved j (Scan.waiting body inner 0)) view) :
    ∃ tick, let d := EchoStart.cursor saved tick (Scan.waiting body inner 2)
      let m := data h (EchoFrameCall.returned s n (EchoBuffer.first xs n)) w
      Passage p g b (EchoStart.cursor saved j (Scan.waiting body inner 0))
        (data h (headState s n) w) d m ∧ alignedService p g b d m = true ∧ Credit p b d view := by
  have slot := point.call.access.frameFn
  simp only [Parser.check,slot,Option.any_some] at localOK
  obtain ⟨code,fn,good⟩ := (Option.any_eq_true ..).mp localOK
  obtain ⟨start,typed,credit⟩ := measure point who locs input ready paid
  obtain ⟨edge,inside⟩ := call point who room fn input typed credit
  obtain ⟨d,u,trail,out⟩ := replay same verified point who room input fn good typed
  obtain ⟨last,past,after⟩ := remaining (original flow slot fn rfl) trail .begin inside
  rcases out with ⟨spent,_,_⟩|⟨front,below,mem⟩
  · obtain ⟨_,_,funded⟩ := after
    rw [Raw.EchoBudget.notSpent funded] at spent
    contradiction
  have stay := restored past rfl rfl below after
  have fit := typedResult (xs := xs) who result (activeType who typed)
  obtain ⟨steps,run,rank⟩ := trail.segment
  have full := start.chain (edge.chain (e := d) (v := u) ⟨steps,run,rank⟩)
  have finish : d = EchoStart.cursor saved d.ticks (Scan.waiting body inner 2) := by
    rw [show d = (⟨d.live,d.saved,d.ticks⟩ : Config) from rfl,front,below]
    rfl
  rw [mem,back room,finish] at full
  rw [finish] at stay
  exact ⟨d.ticks,full,during who typed fit,stay⟩

#print axioms replay
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Parse
