import HostMixedShutdownDrainStep
import HostMixedShutdownParseComplete

/-! Recover the actual writeback spans and frame replay from
    the supplied decoded checks for the drain induction. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch)
open EchoReceive (put putOther)
open EchoWriteback (Entry Slots atSlot)
variable {p : Schema.Program} {g f frame sender shift : Func} {b : Raw.Budget}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n u sent acc tick : Nat} {x y got : Int} {xs ys : List Int}
    {h : Calls.State} {s t out : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {sp lo hi : Span} {sites : EchoFrameCall.Spans}
    {view : Watch} {d : Config} {bs : List UInt8}
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {base : Mutex.Start}

theorem source (b : Raw.Budget)
    (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (verified : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (result : Scan.resultType p = true) (flow : Raw.EchoBudget.Guards.FrameLoop.valid p = true)
    (write : EchoWriteback.verify p = true)
    (types : Scan.types p = true)
    (decisions : Scan.Decision.locals p = true)
    (allocates : Scan.Decision.acceptsRecord p = true)
    (shiftProof : EchoShiftInput.verified bs = true)
    (sendProof : EchoSend.verify bs = true)
    (sendFlow : Raw.EchoBudget.Guards.SendLoop.valid p = true)
    (sendCheck : Send.check p = true)
    (sendTypes : writeTypes p = true)
    (shiftCheck : Slide.check p = true)
    (shiftFlow : Raw.EchoBudget.Guards.ShiftLoop.valid p = true)
    (charges : Charges p sender) :
    Nonempty (Source p g b body inner) := by
  obtain ⟨f,shift,stop,exit,site⟩ := EchoWriteback.verified write
  cases Option.some.inj (site.worker.symm.trans point.worker.receive.worker)
  refine ⟨⟨bs,frame,sender,shift,sp,sites,stop,exit,same,point,site,types,decisions,allocates,
    shiftProof,sendProof,sendFlow,sendCheck,sendTypes,shiftCheck,shiftFlow,?_,charges⟩⟩
  intro h saved x t io xs u acc j view who room input
  dsimp only
  intro ready paid
  exact Send.Parse.complete same verified localOK types result flow point who room input ready paid

#print axioms source
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
