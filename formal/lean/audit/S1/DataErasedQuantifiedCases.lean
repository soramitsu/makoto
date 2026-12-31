import DataErasedQuantifiedPackage
import ValidatorBridgeJoinBranchCases

/-! A caller and a total function. For i in 0..x, match i < 3 and
    check each bound under the corresponding test. The quantified
    conclusion uses the two guarded facts that survive the join. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Quantified.Cases
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def span : Span := ⟨0,0,0⟩
def integer (n : String) : Spec := ⟨.Int n,.MathInt,span⟩
def bound : Spec := ⟨.Bound 0,.MathInt,span⟩
def upper : Spec := ⟨.Lift ⟨.Local 0,.Int .U32,span⟩,.MathInt,span⟩
def range : Binder := ⟨0,"i",.MathInt,some (integer "0",upper)⟩
def test : Spec := ⟨.Binary .Lt bound (integer "3"),.Bool,span⟩
def opposite : Spec := ⟨.Not test,.Bool,span⟩
def conclusion : Spec :=
  let a : Spec := ⟨.Binary .Implies test test,.Bool,span⟩
  let b : Spec := ⟨.Binary .Implies opposite opposite,.Bool,span⟩
  ⟨.Binary .And a b,.Bool,span⟩
def claim (site : Nat) (a : Spec) : GhostStmt := ⟨.Assert a .Auto,site,span⟩
def positive := [claim 2 test]
def negative := [claim 3 opposite]

def choices (reverse wildcard : Bool) (yes no : Script) : List GhostArm :=
  let second := if wildcard then SpecPattern.Wildcard else .Bool reverse
  if reverse then [⟨.Bool false,no⟩,⟨second,yes⟩] else [⟨.Bool true,yes⟩,⟨second,no⟩]

def cases (reverse wildcard : Bool) := choices reverse wildcard positive negative

def proof (arms : List GhostArm) (subject := test) (aim := conclusion) : GhostKind :=
  .AssertForall [range] none aim [⟨.Match subject arms,1,span⟩]

def arg : LocalDecl := ⟨.Source "x" 0,.Int .U32,false,false,span⟩
def out : LocalDecl := ⟨.Temp 0,.Bool,false,false,span⟩
def result : Clause := ⟨⟨.Result,.Bool,span⟩,.Inline,span⟩

def decl (name : String) (ls : List LocalDecl) (code : Block) : Func :=
  ⟨⟨"main",name⟩,true,false,false,false,[],[⟨0,.Value⟩],.Bool,ls,
    [],[result],none,[],[],some code,none,false,span⟩

def callee (k : GhostKind) (answer := true) : Func := decl "test" [arg]
  [⟨.Ghost k,0,span⟩,⟨.Return (some (.Const (.Bool answer))),4,span⟩]

def caller : Func := decl "call" [arg,out]
  [⟨.Call (some 1) (.Fn 5) [.Value (.Copy 0)] [],0,span⟩,⟨.Return (some (.Copy 1)),1,span⟩]

def program (k : GhostKind) (answer := true) : Program :=
  let base := ValidatorBridge.Flow.Entry.Cases.pkg (callee k answer)
  {base with package := "quantified",fns := base.fns ++ [caller]}

theorem orders (r w : Bool) :
    proofAt false (proof (cases r w)) =
      .AssertForall [range] none conclusion [⟨.If test positive negative,1,span⟩] := by
  cases r <;> cases w <;> cbv

theorem malformed : splitOn test [⟨.Bool true,positive⟩] = none ∧
    splitOn test [⟨.Bool true,positive⟩,⟨.Bool true,negative⟩] = none ∧
    splitOn test [⟨.Wildcard,negative⟩,⟨.Bool true,positive⟩] = none ∧
    splitOn bound (cases false false) = none := by cbv

#print axioms orders
#print axioms malformed
end Makoto.S1.Raw.Full.Goal.Erased.Quantified.Cases
