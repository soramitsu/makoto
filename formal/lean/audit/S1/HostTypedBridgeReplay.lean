import HostTypedBridgePending
import HostTypedBridgeDecode

/-! The old and new passes see the same bytes and claims. There is
    an actual admissible nullary entry. Prove its row at every cursor,
    without supplying a callee proof, a meaning or a host transcript. -/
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

theorem previous : Generated.Automatic.check core 64 16 =
    some (original,packet original,[0]) :=
  Generated.Automatic.accepted.mpr ⟨Raw.decodeAll_iff.mpr ⟨256,decoded⟩,regenerated,
    generatedClaims.2,earlier⟩

theorem checked : Fanout.answer core 64 16 96 64 = some (original,packet original,[]) :=
  Fanout.answered.mpr ⟨Fanout.accepted.mpr ⟨_,previous,closed⟩,proved⟩

theorem realized (m : Meaning) : Raw.Full.Goal.Follows original m := by
  intro i g args found
  change ([] : List SpecFn)[i]? = some g at found
  contradiction

theorem available [Meaning] : Static.Admissible original caller [] ∧ Requires original caller [] := by
  refine ⟨⟨rfl,?_,?_,?_⟩,?_,?_⟩
  · intro i v d idx
    contradiction
  · simp
  · simp
  · intro i v d t idx
    contradiction
  intro c inside
  contradiction

theorem allCursors [m : Meaning] (cursor : Nat) (drivers : Drivers) :
    Row original cursor drivers 0 := by
  have ordered := (Generated.Automatic.source previous).2.2.2.1.mp (Fanout.proof proved)
  exact Fanout.row (realized m) (Fanout.declared earlier) ordered pass cursor

theorem certified (drivers : Drivers) : Coverage.Transcript.Certified core original drivers :=
  Fanout.execution checked drivers

#print axioms previous
#print axioms checked
#print axioms realized
#print axioms available
#print axioms allCursors
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout.Demo
