import HostMixedShutdownWorkerRoundUniform
import HostMixedShutdownDrainSource
import HostMixedShutdownDrainReach

/-! Obtain the uniform frame rule from source checks and the
    sender's preservation of the charged world and tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Workers
open Mutex.Accept Duration.SharedEntry
variable {p : Schema.Program}

theorem frameRule {core : List UInt8} (same : ∀ q, Raw.Represents core q ↔ q = p)
    (verified : EchoFrameInput.verified core = true) (localOK : Parser.check p = true)
    (result : Walk.Scan.resultType p = true) (flow : Raw.EchoBudget.Guards.FrameLoop.valid p = true)
    (write : EchoWriteback.verify p = true) (types : Walk.Scan.types p = true)
    (decisions : Walk.Scan.Decision.locals p = true)
    (allocates : Walk.Scan.Decision.acceptsRecord p = true)
    (shiftProof : EchoShiftInput.verified core = true)
    (sendProof : EchoSend.verify core = true)
    (sendFlow : Raw.EchoBudget.Guards.SendLoop.valid p = true)
    (sendCheck : Walk.Send.check p = true)
    (sendTypes : Walk.Send.writeTypes p = true)
    (shiftCheck : Walk.Send.Slide.check p = true)
    (shiftFlow : Raw.EchoBudget.Guards.ShiftLoop.valid p = true)
    (charges : ∀ sender, p.fns[5]? = some sender → Walk.Send.Drain.Charges p sender) :
    FrameRule p Raw.EchoBudget.worker := by
  intro meaning f g decl body x y z q w frame sender sp sites inner loc ops n call point bundle
    accepted pos waiter positive bound lock
  obtain ⟨src⟩ := Walk.Send.Drain.source Raw.EchoBudget.worker same point verified localOK result
    flow write types decisions allocates shiftProof sendProof sendFlow sendCheck sendTypes
    shiftCheck shiftFlow (charges sender point.call.access.sendFn)
  have h := Walk.layout call point.worker bundle (by decide) (by decide)
  have space : 0 < w.data.host.calls.room := by rw [call.carried.space];decide
  intro a io xs index acc j got held start
  exact Walk.Send.Drain.reach src h.who space lock held start

#print axioms frameRule
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
