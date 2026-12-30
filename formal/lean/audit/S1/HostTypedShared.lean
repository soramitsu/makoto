import HostTypedSharedMain

/-! The same two accepted packet ledgers and word-slot check imply
    lifetime and lookup guarantees on the actual task executions.
    Neither unissued identities nor cells after final exit are needed. -/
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

theorem publicationFacts
    (checked : inspect bs depth budget slice = some (p,t,ids)) (only : ids = [10]) :
    Coverage.Transcript.echo bs = some p ∧ Observation.accepts p = true ∧
    Publication.checked p Raw.EchoBudget.worker slice = true := by
  obtain ⟨core,allowed,_⟩ := inspected.mp checked
  have same := (Generated.Automatic.source core).1
  simp only [passes,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at allowed
  rcases allowed with no | ⟨_,other,run⟩
  · cases only.symm.trans no
  obtain ⟨program,_,valid⟩ := sameCore run
  have decoded := (Coverage.Transcript.checked program).1
  cases (same other).mp ((Raw.uniqueAt decoded other).mpr rfl)
  simp only [supports,Bool.and_eq_true,and_assoc] at valid
  obtain ⟨_,safe,_,_,_,_,_,_,publication,_⟩ := valid
  exact ⟨program,safe,publication⟩

def WithShared (bs : Bytes) (p : Schema.Program) (ids : List Nat)
    (drivers : Coverage.Drivers) (fid : Nat) :=
  WithFrames bs p ids drivers fid ∧ SharedFrames.After bs p drivers fid

theorem releaseShared
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (words : ids = [10] → ListenerFrames.check p = true) :
    (ids = [] ∧ ∀ drivers, WithShared bs p [] drivers fid) ∨
    (ids = [10] ∧ fid = 10 ∧ (∃ s, Typed.Detach.Opening p s) ∧
      ∀ policy floor, WithShared bs p ids
        (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) fid) := by
  rcases releaseParents ok words with ⟨none,all⟩|⟨only,start,opening,service⟩
  · exact .inl ⟨none,fun d => ⟨all d,SharedFrames.noHandoff (all d).1.1⟩⟩
  obtain ⟨goal,_,_,_⟩ := releaseIff.mp ok
  have pair := (readScheduled (readBound (readGoals goal).1).1).1
  obtain ⟨source,safe,ready⟩ := publicationFacts (fromPair pair).1 only
  subst fid
  refine .inr ⟨only,rfl,opening,?_⟩
  intro policy floor
  exact ⟨service policy floor,SharedFrames.mixed source (words only) safe ready
    (service policy floor).1.1 (service policy floor).1.2⟩

#print axioms publicationFacts
#print axioms releaseShared
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
