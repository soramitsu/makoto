import HostTypedDriverDecode

/-! The trusted statement is the one regenerated from the decoded
    instructions. The explicit rows here record both path conditions,
    return sites and ranked arguments for independent regression. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Groups.Replay
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def flag := Term.var (.free 0 .Bool)
def sample := Term.ite (.bin .eq flag .yes) (.int 1) (.int 0)
def goal (site : Nat) (left : Bool) (n : Int) : Obligation :=
  ⟨some site,.postcondition,[⟨0,.Bool,.version 0 0⟩],
    [.bin .eq flag (if left then .yes else .no)],
    .bin .eq (.int n) (twice sample sample)⟩
def packetFor (n : Int) : Packet :=
  ⟨[(0,[goal 1 true n,goal 2 false 0])],[[⟨Fixture.reset,false⟩],[]],[],[]⟩

theorem generated : generate (program "1") = some (packetFor 1) := by cbv

theorem publishedExactly (n : Int) : published (packetFor n) =
    [.obligation Fixture.reset,.obligation (goal 1 true n),.obligation (goal 2 false 0)] := rfl

theorem checked :
    Generated.Groups.Replay.verify (core "1") scheme 64 32 = some (program "1",packetFor 1) := by
  apply Generated.Groups.Replay.verified.mpr
  refine ⟨Generated.Groups.inspected.mpr ⟨Generated.Groups.accepted.mpr
    ⟨Raw.decodeAll_iff.mpr ⟨256,decoded⟩,ordered _,generated,rfl,?_⟩,?_⟩,regular,?_⟩
  · rw [Generated.remaining,if_pos regular]
  · cbv
  rw [publishedExactly]
  cbv

theorem positive : Ranked.Correct (program "1") ∧
    (∀ m, Follows (program "1") m →
      @Cooperative.Network.Typed.Contracts.Correct m (program "1")) ∧
    ∀ drivers, Coverage.Transcript.Certified (core "1") (program "1") drivers :=
  Generated.Groups.Replay.correct checked

#print axioms generated
#print axioms publishedExactly
#print axioms checked
#print axioms positive
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
