import HostTypedGroupFixture

/-! Replacing both bodies by forwarding edges, one adding one,
    creates inconsistent equations. An unchecked universal condition
    is true of every packet. No scheme can certify the edited table. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

def cycleOut : SpecFn := {first with body := forward,recursive := false,decreases := []}
def cycleIn : SpecFn := {second with body := Fixture.number (.Binary .Add (call y x) (lit "1"))}
def cycle : Schema.Program := {table "0" with specFns := [cycleOut,cycleIn]}

theorem noModel (M : Meaning) : ¬ Follows cycle M := by
  intro eqs
  have a := (eqs 0 cycleOut [.int 0,.int 0] (by rfl)).1
  change @Meaning.value M 0 [.int 0,.int 0] =
    @Meaning.value M 1 [.int 0,.int 0,.int ("0".toInt?.getD 0)] at a
  rw [parseZero,Option.getD_some] at a
  have b := (eqs 1 cycleIn [.int 0,.int 0,.int 0] (by rfl)).1
  change @Meaning.value M 1 [.int 0,.int 0,.int 0] =
    .int ((@Meaning.value M 0 [.int 0,.int 0]).num + "1".toInt?.getD 0) at b
  have bad := congrArg Image.num (a.trans b)
  rw [Image.numInt,parseOne,Option.getD_some] at bad
  omega

theorem vacuous (t : Packet) : Generated.AllGoals cycle t :=
  fun M eqs => False.elim (noModel M eqs)

theorem noScheme (u : Scheme) : Groups.check cycle u = false := by
  cases ok : Groups.check cycle u with
  | false => rfl
  | true => exact False.elim (noModel _ (Groups.interpreted ok).1)

theorem refused (bs : List UInt8) (u : Scheme) (t : Packet) (ids : List Nat) :
    Generated.Groups.check bs u ≠ some (cycle,t,ids) :=
  fun ok => noModel _ (Generated.Groups.source ok).2.2.1

#print axioms noModel
#print axioms vacuous
#print axioms noScheme
#print axioms refused
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
