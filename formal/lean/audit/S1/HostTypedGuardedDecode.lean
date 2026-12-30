import HostTypedGuardedFixture

/-! The decoded stream includes both complete precondition lists,
    both specification bodies, the ordinary function, and its contract. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem decoded : decodeAt 256 core = some original := by evaluate

#print axioms decoded
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
