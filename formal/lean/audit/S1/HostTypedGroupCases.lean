import HostTypedGroupEntry
import HostTypedGroupResult

/-! The generated packet admits both the raw and typed execution
    theorems. Replacing only the promised value retains every ranking
    and binder check, while the executable goal becomes false. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

theorem proved : Generated.AllGoals (table "1") (rows 1) :=
  (Generated.Groups.concrete checked).2.2.2.2.2.mpr ((exactGoal 1 (existsModel "1")).mpr rfl)

theorem positive :
    Ranked.Correct (table "1") ∧ ∀ m, Follows (table "1") m →
      @Cooperative.Network.Typed.Contracts.Correct m (table "1") :=
  Generated.Groups.ordinary (Generated.Groups.inspected.mp checked).1 regular proved

theorem allDrivers (drivers : Coverage.Drivers) :
    Coverage.Transcript.Certified (raw "1") (table "1") drivers :=
  (Generated.Groups.enough checked ((exactGoal 1 (existsModel "1")).mpr rfl) drivers).2

theorem falseRead : decodeAt 256 (raw "0") = some (table "0") := by evaluate

theorem falseRows : generate (table "0") = some (rows 0) := by cbv

theorem falseGoal :
    Generated.Groups.inspect (raw "0") policy 64 = some (table "0",rows 0,[]) ∧
    (∃ M, Follows (table "0") M) ∧ ¬ Generated.AllGoals (table "0") (rows 0) := by
  refine ⟨Generated.Groups.inspected.mpr ⟨Generated.Groups.accepted.mpr
    ⟨Raw.decodeAll_iff.mpr ⟨256,falseRead⟩,ordered _,falseRows,rfl,?_⟩,?_⟩,⟨_,existsModel "0"⟩,?_⟩
  · rw [Generated.remaining,if_pos (by cbv : Receipts.Regular.permits (table "0") = true)]
  · cbv
  intro all
  exact (by decide : (0 : Int) ≠ 1) ((exactGoal 0 (existsModel "0")).mp (all _ (existsModel "0")))

#print axioms proved
#print axioms positive
#print axioms allDrivers
#print axioms falseGoal
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
