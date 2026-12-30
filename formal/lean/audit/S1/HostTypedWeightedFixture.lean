import HostTypedWeightedSource
import HostTypedGuardedFixture

/-! Both specifications compute x + y - z. The first has integer
    bounds 2x+1 and 2y+1. The second also requires 4x+y+z nonnegative.
    After the transfer, the latter uses the preceding cut for y, the
    positivity guard on x and the original bound on z together. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

def z := Fixture.number (.Local 2)
def plus := Addition.plus
def times (s : String) (v : Spec) := Fixture.number (.Binary .Mul (lit s) v)
def offset (v : Spec) := plus (times "2" v) (lit "1")
def atLeast (v : Spec) := Transfer.le (lit "0") v
def initial := [atLeast (offset x),atLeast (offset y),atLeast z,
  Transfer.le (plus x y) Transfer.cap]
def weighted := plus (plus (times "4" x) y) z
def finalGuard (k : String) := Transfer.le (lit k) weighted
def later (k : String) := [atLeast x,atLeast y,atLeast z,
  Transfer.le (plus x y) Transfer.cap,finalGuard k]
def start (j : Nat) := Fixture.number (.Call j [Fixture.sub x "1",
  if j = 1 then plus y (lit "1") else y,z])
def difference := Fixture.number (.Binary .Sub y z)
def declaration (g : SpecFn) (cs : List Clause) (positive : Spec) : SpecFn :=
  {g with
    params := [0,1,2]
    locals := g.locals ++ [⟨.Source "z" 0,.MathInt,false,false,sp⟩]
    requires := cs
    body := Fixture.number (.If (Fixture.gt x) positive difference)}
def forward := declaration (Transfer.move "1") initial (start 1)
def backward (k : String) := declaration Transfer.back (later k) (plus (start 0) (lit "1"))
def target := Fixture.number (.Call 0 [Addition.operand 0,Addition.operand 1,lit "0"])
def contract := Fixture.test (.Binary .Eq Addition.result target)
def execute : Func := {Addition.execute true true with ensures := [⟨contract,.SpecFile,sp⟩]}

def program (k : String) : Schema.Program :=
  {Addition.original with specFns := [forward,backward k],fns := [execute]}
def original := program "0"
def core := Calls.Series.Demo.bytes original
def result : Form := ⟨0,[1,1,-1]⟩
def hints : Table := [result,result]
def witnesses : Witnesses := [[1,0,0],[1,0,0]]

def firstBound : Steps := [⟨[1,0,0,0],2⟩]
def bodySteps : Steps := [⟨[0,0,1,0,0],2⟩,⟨[4,0,0,1,0,1],1⟩]
def bodies : Proofs := [⟨firstBound,[],bodySteps⟩,{}]
def secondBound : Cut := ⟨[0,1,0,0,0],2⟩
def joint : Cut := ⟨[0,0,1,0,4,1],1⟩
def claims : List Steps :=
  [[],[secondBound],[],[],[secondBound,joint]] ++ List.replicate 10 []
def evidence : Generated.Groups.Combinations.Certificate := ⟨bodies,claims⟩

@[cbv_eval] theorem parseTwo : "2".toInt? = some 2 := Int.toInt?_repr 2
@[cbv_eval] theorem parseFour : "4".toInt? = some 4 := Int.toInt?_repr 4

theorem ordered : Groups.check original Addition.ranks = true := by cbv
theorem regular : Receipts.Regular.permits original = true := by cbv

theorem reviewed : Weighted.review original hints witnesses bodies 16 = true := by cbv

theorem strict : Guarded.review original hints witnesses 16 = false := by cbv

theorem modelExists : Follows original (Groups.model original Addition.ranks) :=
  (Groups.interpreted ordered).1

#print axioms ordered
#print axioms regular
#print axioms reviewed
#print axioms strict
#print axioms modelExists
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Guarded.Weighted.Sample
