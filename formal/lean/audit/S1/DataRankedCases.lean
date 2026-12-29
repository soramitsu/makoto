import DataRankedPackage

/-! Controls for the interpretation check alone. The synthetic
    equations need no executable functions or Rust validator. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Controls
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def sp : Span := ⟨0,0,0⟩
def x (i : Nat) : Spec := ⟨.Local i,.MathInt,sp⟩
def lit (d : String) : Spec := ⟨.Int d,.MathInt,sp⟩
def prop (k : SpecKind) : Spec := ⟨k,.Bool,sp⟩
def sub (i : Nat) (d : String) : Spec := ⟨.Binary .Sub (x i) (lit d),.MathInt,sp⟩

def decl (name : String) (args : List Nat) (body : Spec) : SpecFn :=
  ⟨⟨"group",name⟩,args,args.map (fun i => ⟨.Source name i,.MathInt,false,false,sp⟩),
    .Bool,[],[],body,true,false,false,sp⟩

def group (guardOp : SpecBinOp) (i : Nat) (d : String) : Program :=
  let first := decl "first" [0] (prop (.If (prop (.Binary guardOp (x 0) (lit "0")))
    (prop (.Call 2 [])) (prop (.Call i [x 0,sub 0 d]))))
  let second := decl "second" [0,1] (prop (.If (prop (.Binary .Ge (x 1) (lit "1")))
    (prop (.Not (prop (.Call 0 [sub 1 "1"])))) (prop (.Bool false))))
  let last := decl "last" [] (prop (.Bool true))
  ⟨"group",["main"],[],[],[first,second,last],[],[],[],none⟩

def plan : Plan := ⟨fun i => if i = 2 then 0 else 1,fun i => if i = 1 then 1 else 0⟩

@[cbv_eval] theorem parseZero : "0".toInt? = some 0 := Int.toInt?_repr 0
@[cbv_eval] theorem parseOne : "1".toInt? = some 1 := Int.toInt?_repr 1
@[cbv_eval] theorem parseTwo : "2".toInt? = some 2 := Int.toInt?_repr 2
@[cbv_eval] theorem parseNegative : "-1".toInt? = some (-1) := by cbv

theorem mutualCalls : recognized (group .Le 1 "2") plan = true := by cbv

theorem refused :
    recognized (group .Gt 1 "2") plan = false ∧
    recognized (group .Le 1 "0") plan = false ∧
    recognized (group .Le 1 "-1") plan = false ∧
    recognized (group .Le 3 "2") plan = false ∧
    recognized (group .Le 1 "2") {plan with key := fun _ => 0} = false ∧
    recognized (group .Le 1 "2") {plan with level := fun _ => 1} = false := by
  cbv

theorem equations : Follows (group .Le 1 "2") (model (group .Le 1 "2") (plan.rank (group .Le 1 "2"))) :=
  follows (controlled mutualCalls)

#print axioms mutualCalls
#print axioms refused
#print axioms equations
end Makoto.S1.Raw.Full.Goal.Ranked.Controls
