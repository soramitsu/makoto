import HostTypedDurationEntry

/-! Every observed task handoff has the same return guarantee
    and sharp deadline criterion, from generated obligations
    or from the independently checked native release. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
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

open Raw.Full.Goal.WindowsMeaning
variable {r : Table}


theorem taskDuration (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (law : Enforced bs p t ids fid r) :
    ForDrivers p ids fid (fun d => Deadlines.After bs p d fid) := by
  rcases law.2.2 with ⟨rfl,any⟩ | ⟨one,index,opening,service⟩
  · exact .inl ⟨rfl,fun d => Deadlines.ordinary (any d).1.1.1.1.1.1⟩
  subst fid
  refine .inr ⟨one,rfl,opening,?_⟩
  intro size wide policy floor
  have exec := (framedIff.mp (programIff.mp ok).1).1
  have resized : inspect bs depth budget size = some (p,t,ids) :=
    exactSlice.mpr ⟨(executableIff.mp exec).1,.inr wide⟩
  obtain ⟨_,safe,_⟩ := publicationFacts resized one
  exact Deadlines.mixed (pick := policy) (slice := size) (minimum := floor) (worker := Raw.EchoBudget.worker) safe (service size wide policy floor).1.1.1.1.1.1

theorem durationSource (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : Evaluations.calls p r ids = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧
    (Generated.AllGoals p t → Uniform.Contract p r ∧ ForDrivers p ids fid (fun d => Deadlines.After bs p d fid)) := by
  obtain ⟨same,made,_,prove⟩ := Uniform.contract ok checks
  exact ⟨same,made,fun goals => ⟨(prove goals).2,taskDuration ok (prove goals).1⟩⟩

open CoreVC.Native
theorem durationArchive {target : Single.Target} {file : Bytes} {rows : List Bytes} {h : Ofuda.Files.Ledger}
    (ok : Single.check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h)) :
    Generated.AllGoals p t ∧ ForDrivers p ids fid (fun d => Deadlines.After bs p d fid) := by
  obtain ⟨_,_,goals,_,checked,_⟩ := Uniform.archived ok
  exact ⟨goals,taskDuration (Single.checked.mp ok).1 checked⟩

#print axioms taskDuration
#print axioms durationSource
#print axioms durationArchive
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
