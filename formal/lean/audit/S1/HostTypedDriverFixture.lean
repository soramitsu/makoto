import HostTypedDriverSource
import HostTypedGroupFixture

/-! The result comes from a real conditional instruction. The public
    postcondition calls the mutual pair with input-dependent arguments.
    One branch needs a full trip around the cycle plus a reset. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Groups.Replay
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def chosenArg := Fixture.number (.If (Fixture.test (.Local 0)) (lit "1") (lit "0"))
def answerArg := Fixture.number (.Lift ⟨.Result,.Int .U8,sp⟩)
def contractClause := Fixture.test (.Binary .Eq answerArg (Fixture.call chosenArg chosenArg))
def branch (whenTrue : String) : Func :=
  {Fixture.entry "1" with
    params := [⟨0,.Value⟩]
    locals := [⟨.Source "flag" 0,.Bool,false,false,sp⟩]
    ret := .Int .U8
    ensures := [⟨contractClause,.SpecFile,sp⟩]
    body := some [⟨.If (.Copy 0)
      [⟨.Return (some (.Const (.Int whenTrue .U8))),1,sp⟩]
      [⟨.Return (some (.Const (.Int "0" .U8))),2,sp⟩],0,sp⟩]}

def program (s : String) : Schema.Program :=
  {Groups.Demo.table "1" with fns := [branch s]}

def core (s : String) := Calls.Series.Demo.bytes (program s)
def scheme := Groups.Demo.policy

theorem ordered (s : String) : Groups.check (program s) scheme = true :=
  Groups.Demo.ordered "1"

theorem regular : Receipts.Regular.permits (program "1") = true := by cbv

#print axioms ordered
#print axioms regular
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
