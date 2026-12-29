import HostTaskLevelEarn

/-! Raw control counterexamples. A pre-lock switch cannot buy a
    tick. The callback's return can resume a strictly higher level.
    These are graph and cursor tests, with no data interpreter assumed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw

namespace ExampleCuts

def span : Span := ⟨0,0,0⟩

def declaration (name : String) (code : Raw.Block) : Func :=
  ⟨⟨"control",name⟩,false,false,false,false,[],[],.Unit,[],[],[],none,[],
    [.Thread],some code,none,false,span⟩

def caller : Raw.Block :=
  [⟨.WithLock none ⟨0,[]⟩ 1 [],0,span⟩,⟨.Return none,1,span⟩]

def callback : Raw.Block := [⟨.Return none,2,span⟩]

def program : Schema.Program :=
  ⟨"cuts",[],[],[],[],[],[declaration "caller" caller,declaration "callback" callback],[],some 0⟩

def budget : Raw.Budget := ⟨4,2⟩
def initial : Raw.Config Window := ⟨Raw.start Raw.machine 0 caller,[],0⟩
def waiting := Raw.step Raw.machine program budget { moreTasks := true } initial
def callbackEntered := Raw.step Raw.machine program budget {} waiting.state
def callbackReturned := Raw.step Raw.machine program budget {} callbackEntered.state

end ExampleCuts

open ExampleCuts

theorem waitCut :
    review program = .accepted ∧ Raw.beginAt Raw.machine program 0 = some initial ∧
    Sourced program initial ∧ waiting.mark = .wait ∧ waiting.status = .switched ∧
    waiting.state.ticks = initial.ticks ∧ waiting.state.live.stack = initial.live.stack ∧
    waiting.state.live.waited = true ∧ callbackEntered.mark = .call ∧ callbackEntered.status = .running := by
  exact ⟨rfl,rfl,Sourced.begin (i := 0) rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem returnCut :
    Sourced program callbackEntered.state ∧ callbackReturned.mark = .ret ∧ callbackReturned.status = .switched ∧
    callbackReturned.state.ticks = callbackEntered.state.ticks + 1 ∧
    callbackEntered.state.live.fid ≠ callbackReturned.state.live.fid ∧
    ¬ Chain program callbackEntered.state.live.fid callbackReturned.state.live.fid := by
  have checked := waitCut.1
  have prior := waitCut.2.2.1
  refine ⟨?_,rfl,rfl,rfl,?_,?_⟩
  · unfold callbackEntered waiting
    exact prior.step.step
  · exact Nat.one_ne_zero
  intro bad
  have lt : level program 0 < level program 1 := (bad.checked checked).1
  exact Nat.not_lt_zero 1 lt

#print axioms waitCut
#print axioms returnCut
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
