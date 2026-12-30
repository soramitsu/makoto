import HostTypedDriverRows

/-! The public postcondition determines the returned integer for
    every flag. The derivation uses the original expression semantics
    and the very same definitions used to check the decoded entry. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Groups.Replay
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

def digit (b : Bool) : Int := if b then 1 else 0

theorem called {M : Meaning} {s : String} (eqs : Follows (program s) M) (b : Bool) :
    @Meaning.value M 0 [.int (digit b),.int (digit b)] = .int (digit b) := by
  have run : invoke (program s) (eval (program s) 24) 0 [digit b,digit b] = some (digit b) := by
    cases b <;> cbv
  exact invoked eqs (faithful eqs _) run

theorem argument [Meaning] {s : String} {v : View} {b : Bool}
    (current : v.cur 0 = .bool b) : mean (program s) v chosenArg = .int (digit b) := by
  rw [chosenArg,Fixture.number,mean,Fixture.test,mean,current,either]
  cases b
  · rw [if_neg (by simp [Image.yes,Image.bool]),lit,Fixture.number,mean,parseZero]
    rfl
  · rw [if_pos (by rfl),lit,Fixture.number,mean,parseOne]
    rfl

theorem returned [M : Meaning] {s : String} (eqs : Follows (program s) M)
    {b : Bool} {t : Store} {v : Raw.Full.Value}
    (post : Promises (program s) (branch s) [bit b] t v) : image v = .int (digit b) := by
  have one := post ⟨contractClause,.SpecFile,sp⟩ List.mem_cons_self
  let w : View := ⟨finals (branch s) (Goal.inputs [bit b]) t,Goal.inputs [bit b],image v,fun _ => .unit⟩
  have arg : mean (program s) w chosenArg = .int (digit b) := by
    apply argument
    change image (bit b) = .bool b
    simp [bit,image,label,Image.bool]
  change (mean (program s) w contractClause).yes at one
  have math : isBool (program s) .MathInt = false := rfl
  simp only [contractClause,Fixture.test,answerArg,Fixture.number,Fixture.call,mean,means,arg,
    math,if_false,Bool.false_eq_true,called eqs b,meanBinary,judgedYes] at one
  exact one

#print axioms called
#print axioms argument
#print axioms returned
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver.Selection
