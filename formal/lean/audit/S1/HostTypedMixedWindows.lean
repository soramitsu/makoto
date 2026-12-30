import HostTypedMixedRows
import HostScheduleWindows

/-! Lift the actual paired Windows checker to the mixed scheduler contract.
    Every function outside the identified task list executes on the allocating
    engine, including all ordinary functions of a service package. -/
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
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {left right : Ofuda.Header}
    {R : Typed.Mixed.Property}

theorem mixedSource (runs : Typed.Mixed.Realizes R)
    (ok : inspect bs depth budget slice = some (p,t,ids)) (goals : Generated.AllGoals p t) :
    Typed.Mixed.Outside R bs p ids ∧ (ids = [] ∨ ids = [10]) ∧
    ∀ policy floor, Typed.Mixed.Certified R bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) := by
  obtain ⟨check,allowed,_⟩ := inspected.mp ok
  have dec := (Generated.Automatic.accepted.mp check).1
  refine ⟨Typed.Mixed.generated runs check goals,?_,fun policy floor =>
    Typed.Mixed.certified runs dec ((correct ok).2.2.2 goals policy floor)⟩
  simp only [passes,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq] at allowed
  exact allowed.imp_right And.left

theorem mixedPair (runs : Typed.Mixed.Realizes R)
    (ok : qualify bs xf xs yf ys depth budget slice = some (p,t,ids,left,right)) :
    Generated.AllGoals p t ∧ Typed.Mixed.Outside R bs p ids ∧ (ids = [] ∨ ids = [10]) ∧
    ∀ policy floor, Typed.Mixed.Certified R bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) := by
  obtain ⟨read,goals⟩ := fromPair ok
  exact ⟨goals,mixedSource runs read goals⟩

theorem mixedScheduled (runs : Typed.Mixed.Realizes R)
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid)) :
    p.entry = some fid ∧ Generated.AllGoals p t ∧
    Typed.Mixed.Outside R bs p ids ∧ (ids = [] ∨ ids = [10]) ∧
    ∀ policy floor, Typed.Mixed.Certified R bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) := by
  obtain ⟨read,_,index,_⟩ := readScheduled ok
  exact ⟨index,mixedPair runs read⟩

#print axioms mixedSource
#print axioms mixedPair
#print axioms mixedScheduled
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
