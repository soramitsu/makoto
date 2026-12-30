import HostMixedShutdownPublicationStart
import HostMixedShutdownPublicationDecode

/-! Recover the initial statistics cell from the constructor
    reached by the actual listener at either admitted depth. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}


namespace Passage.Frontier.ListenerSteps
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8}


def InitialCell (p : Schema.Program) (req : HostBox.Request emptyObs) (v : Mutex.Start) :=
  ∀ z, readSetup p req v = some z → z.job.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩

theorem initialCell (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (hit : Dispatch.start p req = .handoff v) :
    InitialCell p req v := by
  simp only [Publication.checked,Bool.and_eq_true] at ok
  have start : TracePrefix.Covers (InitialCell p req) (Dispatch.start p req) := by
    apply TracePrefix.start source ok.1.1 id args depth
    intro r x q addr cap ctx _ y filled _ time _ z read
    have built : ∃ job, make p req.budget (Publication.listener req r x q addr y) = some job ∧
        job.atSite = Decision.instruction ∧ job.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩ := by
      by_cases two : req.budget.depth = 2
      · simp only [reader,Publication.listener,two,if_true] at ctx ⊢
        exact Shallow.existsRequest ctx ok.1.1 two filled time
      simp only [reader,Publication.listener,two,if_false] at ctx ⊢
      exact made ctx (Shallow.facts ok.1.1).1 filled time
    obtain ⟨job,mk,_,cell⟩ := built
    have fields := Publication.readSlots ctx ok.2 mk
    cases Option.some.inj (read.symm.trans fields)
    exact cell
  rw [hit] at start
  exact start

#print axioms initialCell
end Passage.Frontier.ListenerSteps
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
