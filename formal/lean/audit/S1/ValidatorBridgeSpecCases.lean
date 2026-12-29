import ValidatorBridgeSpecChecks

/-! Isolated E0910 controls, including the dependencies an ordinary
    executable call visitor cannot see. These inputs do not exercise
    separate declaration, typing or decreases checks. -/
namespace Makoto.S1.ValidatorBridge.GraphCases
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private def span : Span := ⟨0,0,0⟩
private def expr (k : SpecKind) (t : Ty := .Bool) : Spec := ⟨k,t,span⟩
private def truth := expr (.Bool true)
private def call (i : Nat) := expr (.Call i [])
private def cast (src dst : Ty) := expr (.Coerce (expr .SelfValue src)) dst
private def binder (t : Ty) : Binder := ⟨0,"b",t,none⟩
private def law (body : Spec) : SpecFn :=
  ⟨⟨"p","s"⟩,[],[],.Bool,[],[],body,false,false,false,span⟩
private def alias (base : Ty) (pred : Spec) : TypeDef := .Refine ⟨⟨"p","r"⟩,base,pred,span⟩
private def program (functions : List SpecFn) (types : List TypeDef := []) : Schema.Program :=
  ⟨"p",[],types,[],functions,[],[],[],none⟩

private def recursive : SpecFn := {law (call 0) with recursive := true, decreases := [truth]}
private def invokesZero := alias .Bool (call 0)

theorem direct : Graphs.check (program [recursive]) = true := by cbv
theorem notDeclared : Graphs.check (program [{recursive with recursive := false}]) = false := by cbv
theorem noMeasure : Graphs.check (program [{recursive with decreases := []}]) = false := by cbv
theorem inMeasure : Graphs.check (program [{recursive with decreases := [call 0]}]) = false := by cbv
theorem required :
    Graphs.check (program [{recursive with requires := [⟨call 0,.Inline,span⟩]}]) = false := by cbv
theorem mutualSpecs : Graphs.check (program [law (call 1),law (call 0)]) = false := by cbv

/-- A recursive declaration still cannot need its own predicate to check
    a parameter, a result or an expression nested in the body. -/
theorem inResult :
    Graphs.check (program [{recursive with ret := .Refined 0}] [invokesZero]) = false := by cbv

theorem parameter :
    let x : LocalDecl := ⟨.Temp 0,.Refined 0,false,false,span⟩
    Graphs.check (program [{recursive with params := [0], locals := [x]}] [invokesZero]) = false := by cbv

theorem intermediate :
    let body := expr (.Struct 0 [expr (.Variant 0 0 [expr .SelfValue (.Refined 0)])])
    Graphs.check (program [law body] [invokesZero]) = false := by cbv

theorem unused :
    let body := expr (.Forall [binder (.Refined 0)] truth)
    Graphs.check (program [law body] [invokesZero]) = false := by cbv

theorem bindings :
    let body := expr (.Match truth [⟨.Bind 0 [none,some (binder (.Refined 0))],truth⟩])
    Graphs.check (program [law body] [invokesZero]) = false := by cbv

theorem bounded :
    let b := {binder .Bool with range := some (truth,call 0)}
    Graphs.check (program [law (expr (.Let b truth truth))]) = false := by cbv

private def record : TypeDef := .Struct
  ⟨⟨"p","record"⟩,[⟨"next",.Box (.Struct 0)⟩,⟨"value",.Enum 1⟩],false,false,none,span⟩
private def choice : TypeDef := .Enum
  ⟨⟨"p","choice"⟩,["n","v"],[[],[.MathMap .Bool (.Shared (.Refined 2))]],none,span⟩

/-- The cycle through the boxed record does not prevent collecting a
    dependency from the last payload. A task handle hides that payload. -/
theorem recursiveType :
    let p := program [{law truth with ret := .Struct 0}] [record,choice,invokesZero]
    Specification.graph p = [[0]] := by cbv

theorem opaqueHandle :
    let p := program [{law truth with ret := .Task (.Struct 0)}] [record,choice,invokesZero]
    Specification.graph p = [[]] := by cbv

theorem badTypeId :
    Specification.graph (program [{law truth with ret := .Struct 99}]) = [[]] := by cbv

theorem predicateSelf :
    Graphs.check (program [] [alias .Bool (cast .Bool (.Refined 0))]) = false := by cbv

theorem mutualPredicates :
    Graphs.check (program [] [alias .Bool (cast .Bool (.Refined 1)),
      alias .Bool (cast .Bool (.Refined 0))]) = false := by cbv

theorem coercionOnly :
    let p := program [] [alias .Bool (expr .SelfValue (.Refined 0))]
    Refinement.graph p = [[]] := by cbv

theorem difference :
    let p := program [] [alias .Bool truth,alias (.Refined 0) truth,
      alias .Bool (cast (.Refined 0) (.Refined 1))]
    Refinement.graph p = [[],[],[1]] := by cbv

theorem contained :
    let p := program [] [alias .Bool (cast (.Refined 1) (.Refined 0)),alias (.Refined 0) truth]
    Graphs.check p = true := by cbv

theorem aliasCycle :
    let p := program [] [alias (.Refined 1) truth,alias (.Refined 0) truth,
      alias .Bool (cast .Bool (.Refined 0))]
    Refinement.graph p = [[],[],[1,0]] := by cbv

theorem inLowerBound :
    let b := {binder .Bool with range := some (cast .Bool (.Refined 0),truth)}
    let p := program [] [alias .Bool (expr (.Exists [b] truth))]
    Graphs.check p = false := by cbv

#print axioms direct
#print axioms required
#print axioms recursiveType
#print axioms difference
#print axioms inLowerBound
end Makoto.S1.ValidatorBridge.GraphCases
