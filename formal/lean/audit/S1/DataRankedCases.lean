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
@[cbv_eval] theorem parseThree : "3".toInt? = some 3 := Int.toInt?_repr 3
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

def seq : Ty := .Seq (.Int .U64)
def items (i : Nat) : Spec := ⟨.Local i,seq,sp⟩
def count (i : Nat) : Spec := ⟨.SeqLen (items i),.MathInt,sp⟩
def part (i : Nat) (lo hi : Spec) : Spec := ⟨.SeqSubrange (items i) lo hi,seq,sp⟩

def halves (guardOp : SpecBinOp) (left right : String) : Program :=
  let front := part 0 (lit "0") ⟨.Binary .Sub (count 0) (lit right),.MathInt,sp⟩
  let tail := part 1 (lit left) (count 1)
  let first := decl "front" [0] (prop (.If (prop (.Binary guardOp (count 0) (lit "0")))
    (prop (.Bool true)) (prop (.Call 1 [items 0,front]))))
  let second := decl "tail" [0,1] (prop (.If (prop (.Binary .Ne (count 1) (lit "0")))
    (prop (.Call 0 [tail])) (prop (.Bool false))))
  let change := fun f : SpecFn => { f with locals := f.locals.map fun d => {d with ty := seq} }
  ⟨"halves",["main"],[],[],[change first,change second],[],[],[],none⟩

theorem sequenceCalls : recognized (halves .Eq "2" "3") plan = true := by cbv

theorem badSlices :
    recognized (halves .Ne "2" "3") plan = false ∧
    recognized (halves .Eq "2" "0") plan = false ∧
    recognized (halves .Eq "2" "-1") plan = false ∧
    recognized (halves .Eq "0" "3") plan = false ∧
    recognized (halves .Eq "-1" "3") plan = false := by
  cbv

#print axioms sequenceCalls
#print axioms badSlices
#print axioms mutualCalls
#print axioms refused
#print axioms equations
end Makoto.S1.Raw.Full.Goal.Ranked.Controls
