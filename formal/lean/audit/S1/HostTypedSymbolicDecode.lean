import HostTypedSymbolicFixture

/-! The original mutually recursive specifications, U64 addition
    and return are recovered from the canonical byte stream. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem decoded : decodeAt 256 core = some original := by evaluate

#print axioms decoded
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
