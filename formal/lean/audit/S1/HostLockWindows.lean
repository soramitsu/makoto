import HostLockAccounted
import HostScheduleWindows

/-! Keep every cooperative outcome, including scheduler refusals
    and deadlocks, distinct from the reference service proof. -/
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

theorem allOutcomes {C V : Type} [DecidableEq V]
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (cur : Raw.Cursor C) (b : Raw.Budget) (codes : Codes V) (seed : Seed)
    (answers : List (Network.Answer V)) :
    p.entry = some fid ∧ Generated.AllGoals p t ∧
    (∀ policy floor, Certified bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker)))) ∧
    Registry.LockStack.Accounted cur p b codes fid seed answers := by
  obtain ⟨read,_,index,verified⟩ := readScheduled ok
  obtain ⟨inspectedCore,goals⟩ := fromPair read
  exact ⟨index,goals,(correct inspectedCore).2.2.2 goals,
    Registry.LockStack.accounted verified seed answers⟩

#print axioms allOutcomes
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
