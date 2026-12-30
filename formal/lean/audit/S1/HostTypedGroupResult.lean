import HostTypedGroupFixture

/-! Compute the original postcondition via the two declaration
    equations. This run uses the phase edge, the second-coordinate
    edge, and the first-coordinate edge before returning. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

variable {M : Meaning} {goal : String}

private theorem choose (z : Int) (a b : Image) :
    either (judged (z > 0)).yes a b = if z > 0 then a else b := by
  unfold either
  by_cases pos : z > 0
  · rw [if_pos (judgedYes.mpr pos),if_pos pos]
  rw [if_neg (fun yes => pos (judgedYes.mp yes)),if_neg pos]

theorem firstEquation (eqs : Follows (table goal) M) (u v : Int) :
    @Meaning.value M 0 [.int u,.int v] =
      if u > 0 then
        if v > 0 then @Meaning.value M 1 [.int v,.int u,.int 0]
        else @Meaning.value M 0 [.int (u-1),.int u]
      else .int v := by
  have h := (eqs 0 first [.int u,.int v] (by rfl)).1
  have math : isBool (table goal) .MathInt = false := rfl
  have zero : "0".toInt?.getD 0 = 0 := by rw [parseZero]; rfl
  have one : "1".toInt?.getD 0 = 1 := by rw [parseOne]; rfl
  simp only [first,spec,forward,gt,sub,lit,Fixture.number,Fixture.test,x,y,call,mean,means,View.given,
    zero,one,meanBinary,compared,intOp,numeric,math,Image.numInt,if_false,Bool.false_eq_true] at h
  rw [h,choose,choose]
  rfl

theorem secondEquation (eqs : Follows (table goal) M) (u v w : Int) :
    @Meaning.value M 1 [.int u,.int v,.int w] =
      if u > 0 then @Meaning.value M 0 [.int v,.int (u-1)] else .int w := by
  have h := (eqs 1 second [.int u,.int v,.int w] (by rfl)).1
  have math : isBool (table goal) .MathInt = false := rfl
  have zero : "0".toInt?.getD 0 = 0 := by rw [parseZero]; rfl
  have one : "1".toInt?.getD 0 = 1 := by rw [parseOne]; rfl
  simp only [second,spec,gt,sub,lit,Fixture.number,Fixture.test,x,y,z,call,mean,means,View.given,
    zero,one,meanBinary,compared,intOp,numeric,math,Image.numInt,if_false,Bool.false_eq_true] at h
  rw [h,choose]
  rfl

theorem valueAt (eqs : Follows (table goal) M) :
    @Meaning.value M 0 [.int 1,.int 1] = .int 1 := by
  have base : @Meaning.value M 0 [.int 0,.int 1] = .int 1 := by
    simpa using firstEquation eqs 0 1
  have reset : @Meaning.value M 0 [.int 1,.int 0] = .int 1 := by
    simpa [base] using firstEquation eqs 1 0
  have back : @Meaning.value M 1 [.int 1,.int 1,.int 0] = .int 1 := by
    simpa [reset] using secondEquation eqs 1 1 0
  simpa [back] using firstEquation eqs 1 1

theorem exactGoal (n : Int) (eqs : Follows (table goal) M) :
    Generated.Groups.Proven (table goal) (rows n) M ↔ n = 1 := by
  constructor
  · intro proof
    have claim := proof (.obligation (answer n)) (by rw [exactRows]; simp)
    have hit := claim (fun _ => .unit) (by simp [answer]) (by simp [answer])
    change @Meaning.value M 0 [.int 1,.int 1] = .int n at hit
    rw [valueAt eqs] at hit
    exact congrArg Image.num hit.symm
  rintro rfl claim member
  letI : Meaning := M
  rw [exactRows] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact major false tx
  intro _ _ _
  exact valueAt eqs

#print axioms firstEquation
#print axioms secondEquation
#print axioms valueAt
#print axioms exactGoal
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
