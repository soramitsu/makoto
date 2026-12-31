import HostTypedLexRows

/-! Recheck the canonical bytes through the original decoder and the
    unchanged declaration and executable generators. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
open Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Lexicographic
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 65536

theorem decoded : decodeAt 256 (bytes "1") = some (fixture "1") := by evaluate

theorem regular : Receipts.Regular.permits (fixture "1") = true := by cbv

theorem checked :
    Generated.Lexicographic.check (bytes "1") 12 = some (fixture "1",packet 1,[]) := by
  apply Generated.Lexicographic.accepted.mpr
  refine ⟨Raw.decodeAll_iff.mpr ⟨256,decoded⟩,ranked _,produced,?_,?_⟩
  · rfl
  rw [Generated.remaining,if_pos regular]

#print axioms decoded
#print axioms regular
#print axioms checked
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
