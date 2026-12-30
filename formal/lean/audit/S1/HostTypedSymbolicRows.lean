import HostTypedSymbolicDecode

/-! Both original overflow and postcondition claims are checked.
    In particular the proof uses the assignment equation and both
    original integer binders, not a table of sampled arguments. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def version (i : Nat) : Var := ⟨i,.Int .U64,.version i 0⟩
def ref (i : Nat) := Term.var (version i).name
def total := Term.bin .add (ref 0) (ref 1)
def facts := [(ref 0).range .U64,(ref 1).range .U64,.bin .le total (.int (Goal.high .U64))]
def safety : Obligation :=
  ⟨some 0,.overflow,[version 0,version 1],facts,total.range .U64⟩
def post (i : Nat) : Obligation :=
  ⟨some 1,.postcondition,[version 0,version 1,version 2],
    facts ++ [.bin .eq (ref 2) total,(ref 2).range .U64],
    .bin .eq (ref i) (.app 0 (.cons (ref 0) (.cons (ref 1) .nil)))⟩
def rows (i : Nat) : Packet := ⟨[(0,[safety,post i])],[[],[]],[],[]⟩

theorem generated : generate original = some (rows 2) := by cbv

theorem checked :
    Generated.Groups.Induction.verify core ranks hints 64 32 = some (original,rows 2) := by
  apply Generated.Groups.Induction.verified.mpr
  refine ⟨Generated.Groups.inspected.mpr ⟨Generated.Groups.accepted.mpr
    ⟨Raw.decodeAll_iff.mpr ⟨256,decoded⟩,ordered,generated,rfl,?_⟩,?_⟩,regular,reviewed,?_⟩
  · rw [Generated.remaining,if_pos regular]
  · cbv
  cbv

theorem execution : Ranked.Correct original ∧
    (∀ m, Follows original m → @Cooperative.Network.Typed.Contracts.Correct m original) ∧
    ∀ drivers, Coverage.Transcript.Certified core original drivers :=
  Generated.Groups.Induction.correct checked

#print axioms generated
#print axioms checked
#print axioms execution
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
