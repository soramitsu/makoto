import HostTypedBridgeAnswers
import HostTypedLexFixture

/-! A host clock followed by two calls with different arities.
    The first helper branches. Its result discharges a precondition
    of the third operand of the following call. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout.Demo
open Schema Raw Full Raw.Full.Goal Machine.VC Sequence
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 65536
open Ranked.LexRank Ranked.LexRank.Fixture
def uint := Ty.Int .U8
def byte (k : String) := (Schema.Operand.Const (.Int k .U8))
def known (v : SpecKind) (k : String) : Clause :=
  ⟨test (.Binary .Eq ⟨v,uint,sp⟩ ⟨.Int k,uint,sp⟩),.SpecFile,sp⟩
def unary : Func := {Fixture.entry "1" with
  name := ⟨"main","first"⟩
  params := [⟨0,.Value⟩]
  locals := [⟨.Source "ok" 0,.Bool,false,false,sp⟩]
  ret := uint
  ensures := [known .Result "37"]
  body := some [⟨.If (.Copy 0) [⟨.Return (some (byte "37")),1,sp⟩]
    [⟨.Return (some (byte "37")),2,sp⟩],0,sp⟩]}
def triple (answer : String) : Func := {Fixture.entry "1" with
  name := ⟨"main","third"⟩
  params := [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩]
  locals := [⟨.Source "one" 0,uint,false,false,sp⟩,⟨.Source "two" 0,uint,false,false,sp⟩,
    ⟨.Source "three" 0,uint,false,false,sp⟩]
  ret := uint
  requires := [known (.Local 2) "37"]
  ensures := [known .Result answer]
  body := some [⟨.Return (some (.Copy 2)),0,sp⟩]}
def caller : Func := {Fixture.entry "1" with
  locals := [⟨.Temp 0,.Int .I64,false,false,sp⟩,⟨.Temp 1,uint,false,false,sp⟩,⟨.Temp 2,uint,false,false,sp⟩]
  effects := [.Time]
  ret := uint
  ensures := [known .Result "37"]
  body := some [⟨.Call (some 0) (.Fn 3) [] [],0,sp⟩,
    ⟨.Call (some 1) (.Fn 1) [.Value (.Const (.Bool true))] [],1,sp⟩,
    ⟨.Call (some 2) (.Fn 2) [.Value (byte "8"),.Value (byte "1"),.Value (.Copy 1)] [],2,sp⟩,
    ⟨.Return (some (.Copy 2)),3,sp⟩]}
def usingClock (clock : Func) (answer : String) : Schema.Program :=
  {Fixture.fixture "1" with fns := [caller,unary,triple answer,clock],specFns := []}

def timeless : Schema.Span := ⟨4294967295,0,0⟩
def clock : Func := {Fixture.entry "1" with
  name := ⟨"@builtin","os_unix_ms"⟩
  effects := [.Time]
  ret := .Int .I64
  intrinsic := some (.Host .UnixMs)
  ensures := [⟨⟨.Bool true,.Bool,timeless⟩,.Intrinsic,timeless⟩]
  body := none
  span := timeless}
def original := usingClock clock "37"
def wrong := usingClock clock "38"
def core := Calls.Series.Demo.bytes original

@[cbv_eval] theorem parseEight : "8".toInt? = some 8 := Int.toInt?_repr 8
@[cbv_eval] theorem parseGood : "37".toInt? = some 37 := Int.toInt?_repr 37
@[cbv_eval] theorem parseBad : "38".toInt? = some 38 := Int.toInt?_repr 38

theorem children : Fanout.candidates original = [1,2] := by cbv
theorem pass : Fanout.accepts original 0 [1,2] 96 = true := by cbv

theorem missing : Fanout.accepts original 0 [2] 96 = false ∧
    Fanout.accepts original 0 [1] 96 = false := by constructor <;> cbv

theorem closed : Fanout.left original 96 [0] = [] := by
  simp [left,residual,children,pass]

theorem retained : Fanout.residual original (fun _ => [1]) 96 [0] = [0] ∧
    Fanout.residual original (fun _ => [2]) 96 [0] = [0] := by
  simp [residual,missing]

#print axioms children
#print axioms pass
#print axioms missing
#print axioms closed
#print axioms retained
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Fanout.Demo
