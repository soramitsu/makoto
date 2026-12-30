import HostTypedBridgeFixture

/-! Decode the complete canonical test package. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout.Demo
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 65536
open Ranked.LexRank Ranked.LexRank.Fixture

theorem decoded : decodeAt 256 core = some original := by evaluate

#print axioms decoded
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout.Demo
