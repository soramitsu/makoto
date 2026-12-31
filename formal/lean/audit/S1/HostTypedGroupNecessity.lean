import HostTypedGroupFixture

/-! If an application is the entire denotation of a body at the
    given input, any order controlling that body must include the edge.
    Compare two candidate meanings that differ only on that call.
    Neither candidate is assumed to satisfy the equations. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

variable {p : Schema.Program} {i j : Nat} {g : SpecFn}
    {xs ys : List Image} {r : Ranked.Order} {goal : String}

theorem required (law : Ranked.Controlled p r) (idx : p.specFns[i]? = some g)
    (literal : ∀ M, @mean M p (.given g xs) g.body = @Meaning.value M j ys) :
    Ranked.Earlier p r j ys i xs := by
  classical
  apply Classical.byContradiction
  intro no
  let A : Meaning := ⟨fun _ _ => .int 0,fun _ _ => False⟩
  let B : Meaning := ⟨fun k zs => if k = j ∧ zs = ys then .int 1 else .int 0,
    fun _ _ => False⟩
  have agrees : Ranked.Agree p r A B i xs := by
    intro k zs lt
    have diff : ¬(k = j ∧ zs = ys) := by
      rintro ⟨rfl,rfl⟩
      exact no lt
    exact ⟨(if_neg diff).symm,rfl⟩
  have bad := law idx agrees
  rw [literal A,literal B] at bad
  have eq : @Meaning.value B j ys = .int 1 := if_pos ⟨rfl,rfl⟩
  rw [eq] at bad
  exact (by decide : (0 : Int) ≠ 1) (congrArg Image.num bad)

private theorem choose (z : Int) (a b : Image) :
    either (judged (z > 0)).yes a b = if z > 0 then a else b := by
  unfold either
  by_cases pos : z > 0
  · rw [if_pos (judgedYes.mpr pos),if_pos pos]
  rw [if_neg (fun yes => pos (judgedYes.mp yes)),if_neg pos]

theorem firstBody (M : Meaning) (u v : Int) :
    @mean M (table goal) (.given first [.int u,.int v]) first.body =
      if u > 0 then
        if v > 0 then @Meaning.value M 1 [.int v,.int u,.int 0]
        else @Meaning.value M 0 [.int (u-1),.int u]
      else .int v := by
  have math : isBool (table goal) .MathInt = false := rfl
  have zero : "0".toInt?.getD 0 = 0 := by rw [parseZero]; rfl
  have one : "1".toInt?.getD 0 = 1 := by rw [parseOne]; rfl
  simp only [first,spec,forward,gt,sub,lit,Fixture.number,Fixture.test,x,y,call,mean,means,View.given,
    zero,one,meanBinary,compared,intOp,numeric,math,Image.numInt,if_false,Bool.false_eq_true]
  rw [choose,choose]
  rfl

theorem secondBody (M : Meaning) (u v w : Int) :
    @mean M (table goal) (.given second [.int u,.int v,.int w]) second.body =
      if u > 0 then @Meaning.value M 0 [.int v,.int (u-1)] else .int w := by
  have math : isBool (table goal) .MathInt = false := rfl
  have zero : "0".toInt?.getD 0 = 0 := by rw [parseZero]; rfl
  have one : "1".toInt?.getD 0 = 1 := by rw [parseOne]; rfl
  simp only [second,spec,gt,sub,lit,Fixture.number,Fixture.test,x,y,z,call,mean,means,View.given,
    zero,one,meanBinary,compared,intOp,numeric,math,Image.numInt,if_false,Bool.false_eq_true]
  rw [choose]
  rfl

#print axioms required
#print axioms firstBody
#print axioms secondBody
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
