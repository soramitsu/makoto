import HostTypedLexFixture

/-! A circular specification can make an unguarded universal
    implication hold for every packet. The source check rules out
    every such program, independently of the evidence or budget. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
open Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Lexicographic
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 65536

def cycle : SpecFn := {spec "1" with body := number (.Binary .Add (call x y) (lit "1"))}
def impossible : Schema.Program := {fixture "0" with specFns := [cycle]}

theorem empty (M : Meaning) : ¬ Follows impossible M := by
  intro h
  have eq := (h 0 cycle [.int 0,.int 0] (by rfl)).1
  let out := @Meaning.value M 0 [.int 0,.int 0]
  change out = Image.int (out.num + "1".toInt?.getD 0) at eq
  have bad := congrArg Image.num eq
  rw [Image.numInt,parseOne,Option.getD_some] at bad
  omega

theorem vacuous (t : Packet) : Generated.AllGoals impossible t :=
  fun M h => False.elim (empty M h)

theorem refused (bs : List UInt8) (n : Nat) (t : Packet) (ids : List Nat) :
    Generated.Lexicographic.check bs n ≠ some (impossible,t,ids) :=
  fun ok => empty _ (Generated.Lexicographic.source ok).2.2.1

theorem incomplete (n : Nat) : LexRank.check impossible n = false := by
  cases ok : LexRank.check impossible n with
  | false => rfl
  | true => exact False.elim (empty _ (interpreted ok).1)

#print axioms empty
#print axioms vacuous
#print axioms refused
#print axioms incomplete
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
