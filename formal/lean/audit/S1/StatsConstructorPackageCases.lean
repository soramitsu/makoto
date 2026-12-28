import StatsConstructorPackage

/-! Check coexistence with an ordinary caller, a helper with an
    assertion, and a two-field constructor in a single proof table. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Composed.Cases
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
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

private def helper : Func :=
  ⟨⟨"app","helper"⟩,false,false,false,false,[],[],.Unit,[],
    [],[],none,[],[],some [⟨.Ghost (.Assert ⟨.Bool true,.Bool,sp⟩ .Auto),12,sp⟩,
      ⟨.Return none,13,sp⟩],none,false,sp⟩
private def caller : Func :=
  {helper with name := ⟨"app","main"⟩, body := some [⟨.Call none (.Fn 1) [] [],14,sp⟩,⟨.Return none,15,sp⟩]}
private def mixed : Program := {prog .U32 sample with fns := [sample,helper,caller], entry := some 2}
private def replay : Replay Bool where
  check := fun a g => a && decide (g.claim = .prop true)
  sound := by
    intro m p a g ok ρ _ _
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    simp [ok.2]

private def keys : Labels := [(some 10,.refinement),(some 11,.refinement),(some 11,.postcondition)]
private def rows : List (Row Bool) := [.constructor keys,.ordinary [true],.ordinary []]

theorem accepted : Calls.accepts handed mixed = true := by cbv
theorem acyclic : layered mixed = true := by cbv
theorem modeled : Laws.modeled mixed id = true := by cbv
theorem registered : table replay Defined.derivations mixed rows = true := by cbv

/-- Every input and resource budget is covered by the joint proof,
    including calls to the independently checked constructor. -/
theorem joint : Exact mixed rows ∧ (∃ m, Follows mixed m) ∧
    ∀ m, Follows mixed m → @Package.Correct m mixed := by
  obtain ⟨m,eqs⟩ := Laws.existsMeaning modeled
  exact ⟨exactReturns eqs accepted registered,⟨m,eqs⟩,
    fun _ follows => package accepted acyclic (covered follows registered)⟩

theorem canonical {fuel : Nat} {bytes : List UInt8} (read : decodeAt fuel bytes = some mixed) :
    verifyAt replay Defined.derivations id fuel bytes rows = some mixed := by
  simp [verifyAt,read,modeled,accepted,acyclic,registered,guard]

theorem labelsRequired :
    let check := function replay Defined.derivations mixed sample
    check (.constructor keys.tail) = false ∧
    check (.constructor (keys ++ keys)) = false ∧
    check (.constructor keys.reverse) = false ∧
    check (.constructor [(some 10,.refinement),(some 11,.postcondition),(some 11,.refinement)]) = false ∧
    check (.constructor [(some 9,.refinement),(some 11,.refinement),(some 11,.postcondition)]) = false := by
  cbv

theorem claimsRequired :
    let check := function replay Defined.derivations
    check (prog .U32 inverted) inverted (.constructor keys) = false ∧
    check (prog .U32 mistaken) mistaken (.constructor keys) = false := by cbv

theorem rowsRequired :
    let check := table replay Defined.derivations mixed
    check rows.tail = false ∧ check (rows ++ [.ordinary []]) = false ∧
    check [.ordinary [],.ordinary [true],.ordinary []] = false ∧
    check [.constructor keys,.constructor keys,.ordinary []] = false ∧
    check [.constructor keys,.ordinary [],.ordinary []] = false ∧
    check [.constructor keys,.ordinary [false],.ordinary []] = false ∧
    check [.constructor keys,.ordinary [true],.ordinary [true]] = false := by cbv

/-- The current ordinary call rule cannot use a refined result. -/
private def forwarding : Func :=
  {sample with body := some [⟨.Call (some 1) (.Fn 0) [] [],14,sp⟩,⟨.Return (some (.Move 1)),15,sp⟩]}

theorem remainsOpen : (goals {mixed with fns := [sample,helper,forwarding]} forwarding).isNone = true := by
  cbv

end Makoto.S1.Raw.Full.Goal.Package.Composed.Cases
