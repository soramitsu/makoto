import HostMixedShutdownWorkerRoundReserve
import HostMixedShutdownWorkerReady

/-! Obtain the scanner and all lock continuations with an allowance
    determined from the decoded program. The checked sender preserves
    the IO state required by the next receive after a short write. -/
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

variable {b : Raw.Budget}

theorem fundedScans (layout : Duration.layout p = true)
    (tested : statusTypes p = true) (types : Walk.extentTypes p = true)
    (ok : Walk.Exit.checked p = true) (check : Walk.Scan.types p = true)
    (paid : Raw.EchoBudget.fundedWorker p b = true)
    (rule : FrameRule p b) :
    Scans p b := by
  intro meaning f g decl body x y z q w ran frame sender sp sites inner point loc ops bundle
    accepted pos waiter depth room yes a received read typedAt
  have h := Walk.layout ran.transferred point.worker bundle depth (by omega)
  have space : 0 < w.data.host.calls.room := by
    rw [ran.transferred.carried.space]
    have deep := (Raw.EchoBudget.allowance paid).1
    omega
  have reserved := Walk.Finish.received ran.transferred point h tested types pos waiter room yes received
  have reuse := Walk.Rounds.received ran.transferred point h tested types pos waiter room yes received
  have ready := Raw.EchoBudget.Guards.fundedOpen paid ran point a
  have facts := Walk.Rounds.facts (tick := 22) (bs := EchoStart.bytes 4096) (index := 0)
    (n := 1) h point check read typedAt reserved reuse space ready
  obtain ⟨_,held,aligned,credit,path⟩ := facts
  have first := uniformLock ran.transferred point bundle layout accepted tested types ok check pos
    waiter (Raw.EchoBudget.allowance paid).1 rule
  exact prefixEval path (rule (n := 1) ran.transferred point bundle accepted pos waiter
    (by decide) (by decide) first (j := 25) held read.start aligned credit (Walk.Rounds.readCharged w x))

#print axioms fundedScans
end Workers

namespace Passage.Frontier.ListenerSteps.Balance
open Mutex.Accept Duration.SharedEntry
variable {p : Schema.Program} {bs : List UInt8} {slice : Nat} {b : Raw.Budget}

theorem fundedFrames (run : serviceAt bs slice = some p) (extra : frameChecks bs p = true)
    (paid : Raw.EchoBudget.fundedWorker p b = true) : Workers.FrameRule p b := by
  obtain ⟨source,_,valid⟩ := sameCore run
  simp only [supports,Bool.and_eq_true,and_assoc] at valid
  obtain ⟨_,_,_,_,frame,localOK,check,result,_,_,loop,slots,record,
    verified,flow,sender,_,_⟩ := valid
  simp only [frameChecks,Bool.and_eq_true,and_assoc] at extra
  obtain ⟨write,shiftProof,sendTypes,shiftCheck,shiftFlow,net⟩ := extra
  intro meaning f g decl body x y z q w parser send sp sites inner loc ops n call point bundle
    accepted pos waiter positive bound lock
  obtain ⟨src⟩ := Walk.Send.Drain.source b (Raw.uniqueAt (Coverage.Transcript.checked source).1)
    point frame localOK result loop write check slots record shiftProof verified flow sender
    sendTypes shiftCheck shiftFlow (fun receipt charged =>
      Raw.EchoBudget.Guards.SendLoop.charges net flow receipt charged)
  obtain ⟨depth,steps⟩ := Raw.EchoBudget.allowance paid
  have h := Walk.layout call point.worker bundle (by omega) (by omega)
  have space : 0 < w.data.host.calls.room := by rw [call.carried.space];omega
  intro a io xs index acc j got held start
  exact Walk.Send.Drain.reach src h.who space lock held start

#print axioms fundedFrames
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
