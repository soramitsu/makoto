import HostTypedDriverFixture

/-! Direct canonical decoding of the conditional entry point,
    both return instructions and both recursive definitions. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Groups.Replay
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem decoded : decodeAt 256 (core "1") = some (program "1") := by evaluate

#print axioms decoded
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
