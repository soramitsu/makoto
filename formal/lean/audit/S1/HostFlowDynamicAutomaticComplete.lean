import HostFlowDynamicAutomaticReplay
import DataRankedPhaseInvariant

/-! Exact coverage at a fixed expression scan depth. The full
    finite budget suffices for every choice of declared parameters
    and for arbitrary natural levels and phases, including sparse
    assignments with values above the number of declarations. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Generated.Automatic
open Ranked.Phase.Synthesis (grid Keyed keys compress compresses compressed keyed)
variable {p : Schema.Program} {t : Packet} {bs : List UInt8}
    {ids : List Nat} {drivers : Drivers}
    {v : Ranked.Plan} {a : Nat → Nat} {depth budget : Nat}
open NativeProof EvidenceReplay
variable {profile : String} {base : Bytes} {rows : List Bytes}

theorem parameters (p : Schema.Program) : ∃ v, Keyed p v := by
  refine ⟨⟨fun _ => 0,fun i => ((p.specFns[i]?).map (fun f => f.params.headD 0)).getD 0⟩,?_⟩
  intro i f slot
  cases ps : f.params <;> simp [keys,slot,ps]

theorem unrestricted (ok : Recursive.check bs ⟨v,a⟩ depth = some (p,t,ids))
    (declared : Keyed p v) (enough : Ranked.Phase.Synthesis.count (grid p) ≤ budget) :
    check bs depth budget = some (p,t,ids) := by
  obtain ⟨dec,gen,test,left⟩ := Recursive.accepted.mp ok
  apply supplied (v := compress p v) (a := a) _ (compresses declared) enough
  exact Recursive.accepted.mpr ⟨dec,gen,by simpa only [Recursive.localChecks,compressed] using test,left⟩

theorem exhaustive (enough : Ranked.Phase.Synthesis.count (grid p) ≤ budget) :
    check bs depth budget = some (p,t,ids) ↔
    ∃ v a, Keyed p v ∧ Recursive.check bs ⟨v,a⟩ depth = some (p,t,ids) := by
  constructor
  · intro ok
    rcases exactBound.mp ok with old | ⟨j,bound,yes⟩
    · obtain ⟨u,h⟩ := parameters p
      exact ⟨u,fun _ => 0,h,Recursive.original old _ _⟩
    obtain ⟨a,pass⟩ := Recursive.Search.exactSource.mp yes
    exact ⟨_,a,keyed (Ranked.Phase.Synthesis.within (Nat.lt_of_lt_of_le bound (Nat.min_le_right _ _))),pass⟩
  rintro ⟨_,_,declared,ok⟩
  exact unrestricted ok declared enough

theorem exactReplay (enough : Ranked.Phase.Synthesis.count (grid p) ≤ budget) :
    replay bs profile base rows depth budget = some (p,t,ids) ↔
    (∃ v a, Keyed p v ∧ Recursive.check bs ⟨v,a⟩ depth = some (p,t,ids)) ∧
    rowsPass p profile base rows (published t) = true := by
  rw [rechecked,exhaustive enough]

#print axioms parameters
#print axioms unrestricted
#print axioms exhaustive
#print axioms exactReplay
end Generated.Automatic
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
