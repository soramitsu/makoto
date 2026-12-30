import HostTypedExitMain

/-! Both original release ledgers and the existing word-slot check
    certify the listener's reference accounting at normal exit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

def WithExit (bs : Bytes) (p : Schema.Program) (ids : List Nat)
    (drivers : Coverage.Drivers) (fid : Nat) :=
  WithShared bs p ids drivers fid ∧ ExitFrames.After bs p drivers fid

theorem releaseExit
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (words : ids = [10] → ListenerFrames.check p = true) :
    (ids = [] ∧ ∀ drivers, WithExit bs p [] drivers fid) ∨
    (ids = [10] ∧ fid = 10 ∧ (∃ s, Typed.Detach.Opening p s) ∧
      ∀ policy floor, WithExit bs p ids
        (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) fid) := by
  rcases releaseShared ok words with ⟨none,all⟩|⟨only,start,opening,service⟩
  · exact .inl ⟨none,fun d => ⟨all d,ExitFrames.noHandoff (all d).1.1.1⟩⟩
  obtain ⟨goal,_,_,_⟩ := releaseIff.mp ok
  have pair := (readScheduled (readBound (readGoals goal).1).1).1
  obtain ⟨source,safe,ready⟩ := publicationFacts (fromPair pair).1 only
  subst fid
  refine .inr ⟨only,rfl,opening,?_⟩
  intro policy floor
  exact ⟨service policy floor,ExitFrames.mixed source safe ready
    (service policy floor).1.1.1 (service policy floor).1.2 (service policy floor).2⟩

#print axioms releaseExit
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
