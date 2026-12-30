import HostTypedSymbolicSource
import HostTypedLexFixture

/-! Mutual addition. The first definition transfers a unit from
    the left input to the right. The second increments the result
    after returning. Neither definition calls itself directly, so
    both direct-recursion flags are clear. The joint ordering still
    checks both edges. The executable function uses one checked U64
    addition, with a range premise stated on the full input sum. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def plus (a b : Spec) := Fixture.number (.Binary .Add a b)
def transfer (k : String) : SpecFn :=
  {spec "1" with
    name := ⟨"main","transfer"⟩
    recursive := false
    decreases := []
    body := Fixture.number (.If (gt x)
      (Fixture.number (.Call 1 [Fixture.sub x k,plus y (lit k)])) y)}

def count : SpecFn :=
  {spec "1" with
    name := ⟨"main","count"⟩
    recursive := false
    decreases := []
    body := Fixture.number (.If (gt x)
      (plus (Fixture.call (Fixture.sub x "1") y) (lit "1")) y)}

def operand (i : Nat) := Fixture.number (.Lift ⟨.Local i,.Int .U64,sp⟩)
def result := Fixture.number (.Lift ⟨.Result,.Int .U64,sp⟩)
def upper := Fixture.test (.Binary .Le (plus (operand 0) (operand 1)) (Fixture.number (.IntMax .U64)))
def contract := Fixture.test (.Binary .Eq result (Fixture.call (operand 0) (operand 1)))
def execute (correct guardSum : Bool) : Func :=
  {Fixture.entry "1" with
    name := ⟨"main","add"⟩
    params := [⟨0,.Value⟩,⟨1,.Value⟩]
    locals := [⟨.Source "x" 0,.Int .U64,false,false,sp⟩,⟨.Source "y" 0,.Int .U64,false,false,sp⟩,
      ⟨.Temp 0,.Int .U64,false,false,sp⟩]
    ret := .Int .U64
    requires := if guardSum then [⟨upper,.SpecFile,sp⟩] else []
    ensures := [⟨contract,.SpecFile,sp⟩]
    body := some [⟨.Let 2 (.Binary .Add (.Copy 0) (.Copy 1)),0,sp⟩,
      ⟨.Return (some (.Copy (if correct then 2 else 0))),1,sp⟩]}

def exampleProgram (correct guardSum : Bool) (k : String) : Schema.Program :=
  {fixture "1" with specFns := [transfer k,count],fns := [execute correct guardSum],entry := none}

def original := exampleProgram true true "1"
def core := Calls.Series.Demo.bytes original
def ranks : Groups.Scheme := [⟨0,[0],0⟩,⟨0,[0],0⟩]
def sumForm : Form := ⟨0,[1,1]⟩
def hints : Table := [sumForm,sumForm]

theorem ordered : Groups.check original ranks = true := by cbv
theorem reviewed : Symbolic.review original hints 32 = true := by cbv
theorem regular : Receipts.Regular.permits original = true := by cbv

theorem meaning : Follows original (Groups.model original ranks) := (Groups.interpreted ordered).1

theorem computes {M : Meaning} (eqs : Follows original M)
    (a b : Int) (nonneg : 0 ≤ a) :
    @Meaning.value M 0 [.int a,.int b] = .int (a+b) ∧
    @Meaning.value M 1 [.int a,.int b] = .int (a+b) := by
  have dom : Domain [a,b] := nonneg
  have left := Symbolic.value ordered reviewed eqs (i := 0)
    (g := transfer "1") (f := sumForm) rfl rfl (xs := [a,b]) (by cbv) dom
  have right := Symbolic.value ordered reviewed eqs (i := 1)
    (g := count) (f := sumForm) rfl rfl (xs := [a,b]) (by cbv) dom
  simpa [Form.run,Form.dot,sumForm] using And.intro left right

#print axioms ordered
#print axioms reviewed
#print axioms regular
#print axioms meaning
#print axioms computes
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic.Addition
