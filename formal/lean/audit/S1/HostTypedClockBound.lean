import HostTypedClockSource
import HostTypedDetachWindows
import HostTypedBindingsPosition

/-! The source implication needs only the joint program inspection.
    For the paired packet use the same table and declaration judgment
    on the two witnessed lists. The source route does not read Ofudas. -/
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

theorem serviceTable (read : inspect bs depth budget slice = some (p,t,ids)) :
    Generated.AllGoals p t → ∀ policy floor, Typed.Clock.Package.Correct bs p ids
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) := by
  intro goals policy floor
  obtain ⟨outside,_,all⟩ := mixedSource Typed.Clock.realizes read goals
  have partials : Typed.Clock.Package.Partial p ids := by
    intro i f idx inside
    exact (mixedIndex read idx inside).2.2.2.2.2.2
  exact Typed.Clock.Package.table outside partials (all policy floor)

theorem serviceBound {x y : Ofuda.Files.Ledger}
    (ok : boundScheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,x,y,fid))
    (start : launches bs ids = true) :
    Ofuda.Files.Bound bs xf xs x ∧ Ofuda.Files.Bound bs yf ys y ∧
    p.entry = some fid ∧ ServiceRows.generate p = some t ∧ Generated.AllGoals p t ∧
    ((ids = [] ∧ ∀ drivers, Typed.Clock.Package.Correct bs p [] drivers) ∨
      (ids = [10] ∧ fid = 10 ∧ (∃ s, Typed.Detach.Opening p s) ∧
        ∀ policy floor, Typed.Clock.Package.Correct bs p ids
          (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))))) := by
  obtain ⟨scheduledOK,files⟩ := readBound ok
  obtain ⟨a,b,_⟩ := Ofuda.Files.checked files
  obtain ⟨pair,entry,main,_⟩ := readScheduled scheduledOK
  obtain ⟨read,goals⟩ := fromPair pair
  refine ⟨a,b,main,(correct read).2.1,goals,?_⟩
  by_cases empty : ids = []
  · subst ids
    exact .inl ⟨rfl,Typed.Clock.Package.ordinary (inspected.mp read).1 goals⟩
  obtain ⟨only,i,s,_,launch⟩ := launchesChecked read entry start empty
  exact .inr ⟨only,i,⟨s,launch⟩,serviceTable read goals⟩

#print axioms serviceTable
#print axioms serviceBound
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
