import StatsConstructorVerdict

/-! Constructors vary independently of their declared postconditions.
    These fixtures have different type indices and statement numbers
    from any package-specific observation. -/
namespace Makoto.S1.Raw.Full.StatsConstructor.Cases
open Schema Goal StatsRefinement
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private def sp : Span := ⟨0,0,0⟩
private def base := Ty.Struct 0
private def refined := Ty.Refined 1
private def subject : Spec := ⟨.Result,refined,sp⟩

private def order (t : IntTy) (a : Spec) (x y : Nat) : Spec :=
  let field := fun j => (⟨.Lift ⟨.Field a j,.Int t,sp⟩,.MathInt,sp⟩ : Spec)
  ⟨.Binary .Le (field x) (field y),.Bool,sp⟩

private def eqn (t : IntTy) (j : Nat) (s : String) : Spec :=
  ⟨.Binary .Eq ⟨.Field subject j,.Int t,sp⟩ ⟨.Int s,.Int t,sp⟩,.Bool,sp⟩

private def build (t : IntTy) (r s x y : String) (k := 1) : Func :=
  let body : Block := [
    ⟨.Let 0 (.Struct 0 [.Const (.Int r t),.Const (.Int s t)]),7,sp⟩,
    ⟨.Let 1 (.Coerce (.Move 0)),10,sp⟩,⟨.Return (some (.Move 1)),11,sp⟩]
  let proof : Clause := ⟨order t ⟨.Coerce subject,base,sp⟩ k 0,.Refinement,sp⟩
  let post : Clause := ⟨⟨.Binary .And (eqn t 0 x) (eqn t 1 y),.Bool,sp⟩,.Inline,sp⟩
  ⟨⟨"app","build"⟩,true,false,false,false,[],[],refined,
    [⟨.Temp 3,base,false,false,sp⟩,⟨.Temp 9,refined,false,false,sp⟩],
    [],[proof,post],none,[],[],some body,none,false,sp⟩

private def prog (t : IntTy) (f : Func) : Program :=
  let d : StructDef := ⟨⟨"app","pair"⟩,[⟨"high",.Int t⟩,⟨"low",.Int t⟩],false,false,none,sp⟩
  let e : RefineDef := ⟨⟨"app","ordered"⟩,base,order t ⟨.SelfValue,base,sp⟩ 1 0,sp⟩
  ⟨"app",[],[.Struct d,.Refine e],[],[],[],[f],[],none⟩

private def sample := build .U32 "42" "3" "42" "3"
private def inverted := build .U32 "3" "42" "3" "42"
private def mistaken := build .U32 "42" "3" "42" "4"

@[cbv_eval] private theorem parse42 : "42".toInt? = some 42 := Int.toInt?_repr 42
@[cbv_eval] private theorem parse3 : "3".toInt? = some 3 := Int.toInt?_repr 3
@[cbv_eval] private theorem parse4 : "4".toInt? = some 4 := Int.toInt?_repr 4
@[cbv_eval] private theorem parseBig : "4294967296".toInt? = some 4294967296 := Int.toInt?_repr 4294967296
@[cbv_eval] private theorem parseNegative : "-1".toInt? = some (-1) := Int.toInt?_repr (.negSucc 0)

theorem valid [Meaning] :
    ∃ qs out, goals (prog .U32 sample) sample = some qs ∧ AllValid (prog .U32 sample) qs ∧
    Calls.enter (prog .U32 sample) 0 [] budget 3 = .success out ∧
    Calls.Ensures (prog .U32 sample) 0 [] budget 3 out ∧
    (∃ i, sample.ret = .Refined i ∧ Valid (prog .U32 sample) i out.value) ∧
    ∀ clause ∈ sample.ensures, satisfied out.value clause = some true :=
  StatsConstructor.accepts rfl (by cbv)

theorem invalid [Meaning] :
    (∃ qs, goals (prog .U32 inverted) inverted = some qs ∧ ¬ AllValid (prog .U32 inverted) qs) ∧
    (∃ qs, goals (prog .U32 mistaken) mistaken = some qs ∧ ¬ AllValid (prog .U32 mistaken) qs) :=
  ⟨rejects (by cbv),rejects (by cbv)⟩

theorem unsupported :
    (plan (prog .U32 sample) (build .U32 "42" "3" "42" "3" 0)).isNone = true ∧
    (plan (prog .U32 sample) (build .U32 "4294967296" "3" "42" "3")).isNone = true ∧
    (plan (prog .U32 sample) (build .U32 "42" "3" "42" "-1")).isNone = true ∧
    (plan (prog .U64 sample) sample).isNone = true ∧
    (plan (prog .U32 sample) {sample with ensures := sample.ensures.tail}).isNone = true ∧
    (plan (prog .U32 sample) {sample with body := some []}).isNone = true ∧
    (plan (prog .U32 sample) {sample with effects := [.Io]}).isNone = true := by cbv
end Makoto.S1.Raw.Full.StatsConstructor.Cases
