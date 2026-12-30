import HostTypedWeightedFixture
import HostTypedGuardedPacket

/-! The regenerated statement order matters. Index one is the second
    lower bound and index four is the joint callee bound. These are
    the only public claims supplied with combination proofs. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def tX := Term.var (.free 0 .MathInt)
def tY := Term.var (.free 1 .MathInt)
def tZ := Term.var (.free 2 .MathInt)
def inc (a : Term) := Term.bin .add a (.int 1)
def dec (a : Term) := Term.bin .sub a (.int 1)
def double (a : Term) := inc (.bin .mul (.int 2) a)
def zeroLe (a : Term) := Term.bin .le (.int 0) a
def limit (a b : Term) := Term.bin .le (.bin .add a b) (.int (Goal.high .U64))
def combined (a b c : Term) := Term.bin .add (.bin .add (.bin .mul (.int 4) a) b) c
def weak (a b c : Term) := [zeroLe (double a),zeroLe (double b),zeroLe c,limit a b]
def strong (k : Int) (a b c : Term) :=
  [zeroLe a,zeroLe b,zeroLe c,limit a b,Term.bin .le (.int k) (combined a b c)]

def under (facts : List Term) (q : Term) : SpecQuestions.Question :=
  ⟨⟨none,.specWf,[⟨0,.MathInt,.version 0 0⟩,⟨1,.MathInt,.version 1 0⟩,⟨2,.MathInt,.version 2 0⟩],
    facts ++ [.bin .gt tX (.int 0)],q⟩,false⟩
def firstClaims (k : Int) :=
  (strong k (dec tX) (inc tY) tZ).map (under (weak tX tY tZ))
def secondClaims (k : Int) :=
  (weak (dec tX) tY tZ).map (under (strong k tX tY tZ))

def post := {Addition.post 2 with
  claim := .bin .eq (Addition.ref 2) (.app 0
    (.cons (Addition.ref 0) (.cons (Addition.ref 1) (.cons (.int 0) .nil))))}

def packet (k : Int) : Packet :=
  ⟨[(0,(weak (Addition.ref 0) (Addition.ref 1) (.int 0)).map Transfer.front ++
       [Addition.safety,post])],[firstClaims k,secondClaims k],[],[]⟩

theorem generated : generate original = some (packet 0) := by cbv

theorem counts (k : Int) : (published (packet k)).length = 15 ∧ extra (packet k) = [] :=
  ⟨rfl,rfl⟩

theorem accepted : Generated.Groups.Combinations.transcript original hints 16
    (published (packet 0)) claims = true := by cbv

theorem originalFails :
    (published (packet 0)).all (Generated.Groups.Preconditions.accepts original hints 16) =
      false := by cbv

#print axioms generated
#print axioms counts
#print axioms accepted
#print axioms originalFails
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
