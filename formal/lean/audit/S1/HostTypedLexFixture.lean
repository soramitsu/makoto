import HostTypedLexSource
import DataStreamFixture

/-! A nested reset uses the result of a call on the smaller second
    argument. The second position is unrestricted at either outer call.
    The public postcondition evaluates through both kinds of descent. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
open Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Lexicographic
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 65536

def sp : Span := ⟨0,0,1⟩
def number (k : SpecKind) : Spec := ⟨k,.MathInt,sp⟩
def test (k : SpecKind) : Spec := ⟨k,.Bool,sp⟩
def lit (s : String) := number (.Int s)
def x := number (.Local 0)
def y := number (.Local 1)
def gt (a : Spec) := test (.Binary .Gt a (lit "0"))
def sub (a : Spec) (s : String) := number (.Binary .Sub a (lit s))
def call (a b : Spec) := number (.Call 0 [a,b])
def nested (d : String) :=
  number (.If (gt x)
    (number (.If (gt y) (call (sub x "1") (call x (sub y d))) (call (sub x "1") x))) y)

def spec (d : String) : SpecFn :=
  ⟨⟨"main","nested"⟩,[0,1],[⟨.Source "x" 0,.MathInt,false,false,sp⟩,
    ⟨.Source "y" 0,.MathInt,false,false,sp⟩],
    .MathInt,[],[x,y],nested d,true,false,false,sp⟩

def entry (goal : String) : Func :=
  ⟨⟨"main","main"⟩,true,false,false,false,[],[],.Unit,[],[],
    [⟨test (.Binary .Eq (call (lit "1") (lit "1")) (lit goal)),.SpecFile,sp⟩],
    none,[],[],some [⟨.Return none,0,sp⟩],none,false,sp⟩

def fixture (goal : String) (d : String := "1") : Schema.Program :=
  ⟨"nested",["src/main.mkt"],[],[],[spec d],[],[entry goal],[],some 0⟩
def bytes (goal : String) (d : String := "1") := Calls.Series.Demo.bytes (fixture goal d)

@[cbv_eval] theorem parseZero : "0".toInt? = some 0 := Int.toInt?_repr 0
@[cbv_eval] theorem parseOne : "1".toInt? = some 1 := Int.toInt?_repr 1

theorem ranked (goal : String) : LexRank.check (fixture goal) 12 = true := by
  change LexRank.check (fixture "1") 12 = true
  cbv

theorem changed (goal : String) : LexRank.check (fixture goal "0") 12 = false := by
  change LexRank.check (fixture "1" "0") 12 = false
  cbv

theorem known (goal : String) : Follows (fixture goal) (model (fixture goal)) :=
  (interpreted (ranked goal)).1

#print axioms ranked
#print axioms changed
#print axioms known
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
