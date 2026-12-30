import HostTypedLexEntry
import HostTypedLexProof

/-! The original three declaration goals and one executable goal all
    hold for the nested reset package. Changing only the postcondition
    still generates four rows and a nonempty model class, but the
    implication's AllGoals premise then fails. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
open Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Lexicographic
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 65536

theorem positive :
    Ranked.Correct (fixture "1") ∧ ∀ m, Follows (fixture "1") m →
      @Cooperative.Network.Typed.Contracts.Correct m (fixture "1") :=
  Generated.Lexicographic.ordinary checked regular valid

theorem allDrivers (drivers : Coverage.Drivers) :
    Coverage.Transcript.Certified (bytes "1") (fixture "1") drivers :=
  Generated.Lexicographic.correct checked valid drivers

theorem falseRead : decodeAt 256 (bytes "0") = some (fixture "0") := by evaluate

theorem falseRows : generate (fixture "0") = some (packet 0) := by cbv

theorem falseGoal :
    Generated.Lexicographic.check (bytes "0") 12 = some (fixture "0",packet 0,[]) ∧
    (∃ M, Follows (fixture "0") M) ∧ ¬ Generated.AllGoals (fixture "0") (packet 0) := by
  refine ⟨Generated.Lexicographic.accepted.mpr ⟨Raw.decodeAll_iff.mpr ⟨256,falseRead⟩,
    ranked _,falseRows,rfl,?_⟩,⟨_,known "0"⟩,invalid⟩
  rw [Generated.remaining,if_pos (by cbv : Receipts.Regular.permits (fixture "0") = true)]

#print axioms positive
#print axioms allDrivers
#print axioms falseGoal
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
