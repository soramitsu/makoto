import HostTypedDetachOpening
import HostTypedClockPrefixWindows

/-! Bind the service cut to the Core of both targets by unique
    decoding. Empty residuals retain their all-driver contracts.
    Only the service case needs to check the constructor trace. -/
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

def launches (bs : Bytes) (ids : List Nat) : Bool :=
  ids.isEmpty || (decide (ids = [10]) && (Mutex.Accept.Decision.inspect bs).isSome)

theorem launchesChecked
    (ok : inspect bs depth budget slice = some (p,t,ids))
    (entry : root p n = some fid) (check : launches bs ids = true)
    (active : ids ≠ []) :
    ids = [10] ∧ fid = 10 ∧ ∃ s, Mutex.Accept.Decision.inspect bs = some (p,s) ∧
      Typed.Detach.Opening p s := by
  have unique := (correct ok).1
  have index := (entryChecked ok entry).1
  simp only [launches,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists,Prod.exists] at check
  obtain empty|⟨only,q,s,launch⟩ := check
  · exact False.elim (active empty)
  obtain ⟨same,trace⟩ := Typed.Detach.opening launch
  cases (unique q).mp ((same q).mpr rfl)
  have service := (inspected.mp ok).2.1
  simp only [passes,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at service
  obtain empty|⟨_,q,run⟩ := service
  · exact False.elim (active empty)
  obtain ⟨dec,_,shape⟩ := Coverage.Transcript.checked (sameCore run).1
  cases (unique q).mp ((Raw.uniqueAt dec q).mpr rfl)
  have actual := of_decide_eq_true (Bool.and_eq_true_iff.mp shape).1
  exact ⟨only,Option.some.inj (index.symm.trans actual),s,launch,trace⟩

theorem started
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (check : launches bs ids = true) :
    left.target = "x86_64-pc-windows-msvc" ∧ right.target = "aarch64-pc-windows-msvc" ∧
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Generated.AllGoals p t ∧
    Typed.Clock.Runs bs p ids ∧
    ((ids = [] ∧ ∀ drivers, Certified bs p drivers) ∨
     (ids = [10] ∧ fid = 10 ∧ (∃ s, Typed.Detach.Opening p s) ∧
      ∀ policy floor, Certified bs p
        (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))))) := by
  obtain ⟨pair,entry,_,_⟩ := readScheduled ok
  obtain ⟨x,y,_,same,_,_,goals,_,regular,referenceOK⟩ := qualified pair
  refine ⟨x,y,same,goals,(clockRuns ok).2.2.1,?_⟩
  by_cases empty : ids = []
  · exact .inl ⟨empty,regular empty⟩
  obtain ⟨only,main,s,_,trace⟩ := launchesChecked (fromPair pair).1 entry check empty
  exact .inr ⟨only,main,⟨s,trace⟩,referenceOK⟩

#print axioms launchesChecked
#print axioms started
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
