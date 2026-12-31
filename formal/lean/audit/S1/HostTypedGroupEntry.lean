import HostTypedGroupFixture

/-! The canonical Core bytes are checked directly. All function,
    specification and local-law rows are regenerated from those bytes. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

theorem decoded : decodeAt 256 (raw "1") = some (table "1") := by evaluate
theorem generated : generate (table "1") = some (rows 1) := by cbv
theorem regular : Receipts.Regular.permits (table "1") = true := by cbv

theorem checked : Generated.Groups.inspect (raw "1") policy 64 = some (table "1",rows 1,[]) := by
  apply Generated.Groups.inspected.mpr
  refine ⟨Generated.Groups.accepted.mpr ⟨Raw.decodeAll_iff.mpr ⟨256,decoded⟩,
    ordered _,generated,rfl,?_⟩,?_⟩
  · rw [Generated.remaining,if_pos regular]
  cbv

#print axioms decoded
#print axioms generated
#print axioms regular
#print axioms checked
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
