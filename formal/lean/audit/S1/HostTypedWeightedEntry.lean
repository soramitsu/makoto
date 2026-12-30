import HostTypedWeightedPacket
import HostTypedWeightedDecode

/-! The whole source verifier, including its independent regeneration
    and binder checks, succeeds on the canonical byte stream. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem checked : Generated.Groups.Combinations.verify core Addition.ranks hints
    witnesses evidence 64 16 = some (original,packet 0) := by
  apply Generated.Groups.Combinations.verified.mpr
  refine ⟨Generated.Groups.inspected.mpr ⟨Generated.Groups.accepted.mpr
    ⟨Raw.decodeAll_iff.mpr ⟨256,decoded⟩,ordered,generated,rfl,?_⟩,?_⟩,regular,reviewed,accepted⟩
  · rw [Generated.remaining,if_pos regular]
  cbv

theorem execution : Ranked.Correct original ∧
    (∀ m, Follows original m → @Cooperative.Network.Typed.Contracts.Correct m original) ∧
    ∀ drivers, Coverage.Transcript.Certified core original drivers :=
  Generated.Groups.Combinations.correct checked

#print axioms checked
#print axioms execution
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
