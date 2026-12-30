import HostTypedGuardedDecode
import HostTypedSymbolicRows

/-! Regenerate all eleven claims. Three guard obligations at each
    recursive edge, three at the executable call, then the original
    overflow and return obligations. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def lhs := Term.var (.free 0 .MathInt)
def rhs := Term.var (.free 1 .MathInt)
def terms (a b : Term) : List Term :=
  [.bin .le (.int 0) a,.bin .le (.int 0) b,
    .bin .le (.bin .add a b) (.int (Goal.high .U64))]
def under (q : Term) : SpecQuestions.Question :=
  ⟨⟨none,.specWf,[⟨0,.MathInt,.version 0 0⟩,⟨1,.MathInt,.version 1 0⟩],
    terms lhs rhs ++ [.bin .gt lhs (.int 0)],q⟩,false⟩
def front (q : Term) : Obligation :=
  ⟨none,.specWf,[Addition.version 0,Addition.version 1,⟨2,.Int .U64,.result⟩],
    Addition.facts ++ [(Addition.ref 2).range .U64],q⟩
def packet (k : Int) : Packet :=
  ⟨[(0,(terms (Addition.ref 0) (Addition.ref 1)).map front ++
       [Addition.safety,Addition.post 2])],
    [(terms (.bin .sub lhs (.int k)) (.bin .add rhs (.int k))).map under,
     (terms (.bin .sub lhs (.int 1)) rhs).map under],[],[]⟩

theorem generated : generate original = some (packet 1) := by cbv

theorem counts (k : Int) : (published (packet k)).length = 11 ∧ extra (packet k) = [] :=
  ⟨rfl,rfl⟩

theorem checked : Generated.Groups.Preconditions.verify core Addition.ranks Addition.hints
    witnessRows 64 16 = some (original,packet 1) := by
  apply Generated.Groups.Preconditions.verified.mpr
  refine ⟨Generated.Groups.inspected.mpr ⟨Generated.Groups.accepted.mpr
    ⟨Raw.decodeAll_iff.mpr ⟨256,decoded⟩,ordered,generated,rfl,?_⟩,?_⟩,regular,checkedBodies,?_⟩
  · rw [Generated.remaining,if_pos regular]
  · cbv
  cbv

theorem execution : Ranked.Correct original ∧
    (∀ m, Follows original m → @Cooperative.Network.Typed.Contracts.Correct m original) ∧
    ∀ drivers, Coverage.Transcript.Certified core original drivers :=
  Generated.Groups.Preconditions.correct checked

#print axioms generated
#print axioms counts
#print axioms checked
#print axioms execution
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Transfer
