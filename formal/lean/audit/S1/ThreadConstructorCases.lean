import ThreadConstructorFacts

/-! Identical caller and declaration shapes with three different bodies
    or contracts. All three generate the same number of assumptions.
    Only the first may use those assumptions on its returned value. -/
namespace Makoto.S1.Raw.Full.ThreadQuestions.Cases
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private def sp : Span := ⟨0,0,0⟩
private def base := Ty.Struct 0
private def refined := Ty.Refined 1
private def word := Ty.Int .U32
private def order (a : Spec) : Spec :=
  let field := fun j => (⟨.Lift ⟨.Field a j,word,sp⟩,.MathInt,sp⟩ : Spec)
  ⟨.Binary .Le (field 1) (field 0),.Bool,sp⟩

private def make (x y expected : String) : Func :=
  let result : Spec := ⟨.Result,refined,sp⟩
  let body : Block := [
    ⟨.Let 0 (.Struct 0 [.Const (.Int x .U32),.Const (.Int y .U32)]),1,sp⟩,
    ⟨.Let 1 (.Coerce (.Move 0)),2,sp⟩,⟨.Return (some (.Move 1)),3,sp⟩]
  let eqn := fun j s => (⟨.Binary .Eq ⟨.Field result j,word,sp⟩ ⟨.Int s,word,sp⟩,.Bool,sp⟩ : Spec)
  let proof : Clause := ⟨order ⟨.Coerce result,base,sp⟩,.Refinement,sp⟩
  let post : Clause := ⟨⟨.Binary .And (eqn 0 x) (eqn 1 expected),.Bool,sp⟩,.Inline,sp⟩
  ⟨⟨"test","pair"⟩,true,false,false,false,[],[],refined,
    [⟨.Temp 0,base,false,false,sp⟩,⟨.Temp 1,refined,false,false,sp⟩],
    [],[proof,post],none,[],[],some body,none,false,sp⟩

private def caller : Func :=
  ⟨⟨"test","caller"⟩,true,false,false,false,[],[],refined,[⟨.Temp 2,refined,false,false,sp⟩],
    [],[],none,[],[],some [⟨.Call (some 0) (.Fn 0) [] [],9,sp⟩,
      ⟨.Return (some (.Move 0)),10,sp⟩],none,false,sp⟩

private def program (g : Func) : Program :=
  let d : StructDef := ⟨⟨"test","Pair"⟩,[⟨"high",word⟩,⟨"low",word⟩],false,false,none,sp⟩
  let e : RefineDef := ⟨⟨"test","Ordered"⟩,base,order ⟨.SelfValue,base,sp⟩,sp⟩
  ⟨"test",[],[.Struct d,.Refine e],[],[],[],[g,caller],[],some 1⟩

private def before : Sym := {facts := [.prop true], cur := [none]}
private def projected (g : Func) :=
  call (program g) caller [] 9 3 [5] before (some 0) 0 []

@[cbv_eval] private theorem parse7 : "7".toInt? = some 7 := Int.toInt?_repr 7
@[cbv_eval] private theorem parse8 : "8".toInt? = some 8 := Int.toInt?_repr 8
@[cbv_eval] private theorem parse9 : "9".toInt? = some 9 := Int.toInt?_repr 9

private def answer (g : Func) : Option Bool := do
  let out ← projected g
  let τ ← out.next
  guard (out.goals.isEmpty && out.used == 2 && τ.facts.length == 5 && out.vers == [6])
  StatsConstructor.verdict (program g) g

private def checked [Meaning] (g : Func) (expected : Bool) : Prop :=
  ∃ c out τ, StatsConstructor.plan (program g) g = some c ∧ projected g = some out ∧
    out.next = some τ ∧ out.goals = [] ∧ τ.facts.length = 5 ∧ out.vers = [6] ∧
    ∀ ρ, (∀ h ∈ τ.facts, h.holds (program g) (install ρ 3 c)) ↔ expected = true

private theorem compare [Meaning] {g : Func} {expected : Bool}
    (plain : g.intrinsic = none) (test : answer g = some expected) : checked g expected := by
  simp only [answer,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at test
  obtain ⟨out,made,τ,next,_,⟨⟨⟨empty,_⟩,count⟩,version⟩,verdict⟩ := test
  obtain ⟨_,c,h,_,read,ok⟩ := constructorShape (j := 0) (p := program g) rfl plain made
  cases h
  refine ⟨c,out,τ,read,made,next,empty,count,version,fun ρ => ?_⟩
  rw [created_iff read ok (by rfl) next,verdict]
  simp [before]

theorem accepted [Meaning] : checked (make "9" "7" "7") true := compare rfl (by cbv)
theorem reversed [Meaning] : checked (make "7" "9" "9") false := compare rfl (by cbv)
theorem wrongPost [Meaning] : checked (make "9" "7" "8") false := compare rfl (by cbv)

theorem malformed :
    let p := program (make "9" "7" "7")
    (call p caller [] 9 3 [5] before none 0 []).isNone = true ∧
    (call p caller [] 9 3 [] before (some 0) 0 []).isNone = true ∧
    (call p caller [] 9 3 [5] before (some 0) 0 [.Value (.Copy 0)]).isNone = true ∧
    (call p caller [] 9 3 [5] before (some 1) 0 []).isNone = true ∧
    (call p caller [] 9 3 [5] before (some 0) 2 []).isNone = true ∧
    (call p (make "9" "7" "7") [] 9 3 [5] before (some 0) 0 []).isNone = true := by cbv

end Makoto.S1.Raw.Full.ThreadQuestions.Cases
