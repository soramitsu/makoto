import HostTypedBridgeFixture

/-! The previous structural pass succeeds. Its nonempty residual list
    records one real host caller, independently of the answer checker. -/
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

def packet (p : Schema.Program) : Packet := (generate p).getD ⟨[],[],[],[]⟩

theorem regenerated : generate original = some (packet original) := by
  have yes : (generate original).isSome = true := by cbv
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp yes
  rw [packet,hit]
  rfl

theorem earlier : Generated.remaining original = some [0] := by cbv

theorem generatedClaims : (published (packet original)).length = 5 ∧
    Generated.Automatic.localChecks original (packet original) 64 16 = true := by
  constructor <;> cbv

theorem proved :
    (published (packet original)).all (Generated.Groups.Preconditions.accepts original [] 64) =
      true := by cbv

#print axioms regenerated
#print axioms earlier
#print axioms generatedClaims
#print axioms proved
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout.Demo
