import HostTypedLexFixture

/-! The exact three decrease rows, in traversal order, followed
    by the executable postcondition. All are original public claims. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
open Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Lexicographic
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 65536

def tx := Term.var (.free 0 .MathInt)
def ty := Term.var (.free 1 .MathInt)
def positiveTerm (a : Term) := Term.bin .gt a (.int 0)
def nextTerm (a : Term) := Term.bin .sub a (.int 1)
def twice (a b : Term) := Term.app 0 (.cons a (.cons b .nil))
def decrease (yes : Bool) (a b : Term) : Obligation :=
  ⟨none,.termination,[⟨0,.MathInt,.version 0 0⟩,⟨1,.MathInt,.version 1 0⟩],
    [positiveTerm tx,if yes then positiveTerm ty else .not (positiveTerm ty)],
    descent [a,b] [tx,ty]⟩

def outer := decrease true (nextTerm tx) (twice tx (nextTerm ty))
def inner := decrease true tx (nextTerm ty)
def reset := decrease false (nextTerm tx) tx
def answer (z : Int) : Obligation :=
  ⟨some 0,.postcondition,[],[],.bin .eq (twice (.int 1) (.int 1)) (.int z)⟩
def packet (z : Int) : Packet :=
  ⟨[(0,[answer z])],[[⟨outer,false⟩,⟨inner,false⟩,⟨reset,false⟩]],[],[]⟩

theorem exactRows (z : Int) :
    published (packet z) = [.obligation outer,.obligation inner,.obligation reset,.obligation (answer z)] :=
  rfl

theorem produced : generate (fixture "1") = some (packet 1) := by cbv

#print axioms produced
#print axioms exactRows
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
