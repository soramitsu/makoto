import HostTypedLexFixture

/-! The result used by the public postcondition is forced by the
    original defining equation, including the nested recursive call. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
open Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated.Lexicographic
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 65536

variable {M : Meaning} {goal : String}

theorem equation (eqs : Follows (fixture goal) M) (u v : Int) :
    @Meaning.value M 0 [.int u,.int v] =
      if u > 0 then
        if v > 0 then @Meaning.value M 0 [.int (u-1),@Meaning.value M 0 [.int u,.int (v-1)]]
        else @Meaning.value M 0 [.int (u-1),.int u]
      else .int v := by
  have h := (eqs 0 (spec "1") [.int u,.int v] (by rfl)).1
  have math : isBool (fixture goal) .MathInt = false := rfl
  have zero : "0".toInt?.getD 0 = 0 := by rw [parseZero]; rfl
  have one : "1".toInt?.getD 0 = 1 := by rw [parseOne]; rfl
  simp only [spec,nested,gt,sub,lit,number,test,x,y,call,mean,means,View.given,
    zero,one,meanBinary,compared,intOp,numeric,math,Image.numInt,if_false,Bool.false_eq_true] at h
  rw [h]
  have choose (z : Int) (a b : Image) :
      either (judged (z > 0)).yes a b = if z > 0 then a else b := by
    unfold either
    by_cases pos : z > 0
    · rw [if_pos (judgedYes.mpr pos),if_pos pos]
    rw [if_neg (fun yes => pos (judgedYes.mp yes)),if_neg pos]
  rw [choose,choose]
  rfl

theorem result (eqs : Follows (fixture goal) M) :
    @Meaning.value M 0 [.int 1,.int 1] = .int 1 := by
  have base : @Meaning.value M 0 [.int 0,.int 1] = .int 1 := by
    simpa using equation eqs 0 1
  have middle : @Meaning.value M 0 [.int 1,.int 0] = .int 1 := by
    simpa [base] using equation eqs 1 0
  simpa [middle,base] using equation eqs 1 1

#print axioms equation
#print axioms result
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Fixture
