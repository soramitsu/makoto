import LoanCaller

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

/- The borrower declarations do not depend on the count body.
The four procedures consume the first sixteen positions. -/
namespace Print
open Step.Print

def size (x : String) := Step.Print.both ("(0 : Int) ≤ " ++ x) (x ++ " ≤ (18446744073709551615 : Int)")
def var (x : String) := binder x "Int"
def structureVar (x : String) := binder x "MakotoPkg.m_main.T_Pair"
def atField (p side : String) := p ++ ".f_" ++ side ++ ".f_bytes"

def slice (x : String) :=
  let n := len x
  Step.Print.both ("(0 : Int) ≤ " ++ n)
    (Step.Print.both (n ++ " ≤ (18446744073709551615 : Int)")
      ("∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < " ++ n ++ ") → (" ++ bounds (get x "w0") ++ "))"))

def rowField (x : String) := Step.Print.both (array (x ++ ".f_bytes") "w0" "6" bounds)
    (bounds (x ++ ".f_flag"))

def record (x : String) := Step.Print.both (rowField (x ++ ".f_left")) (rowField (x ++ ".f_right"))

def checkedIndex (v : VC) (x n place : String) :=
  v.extend [var x] [x ++ " = (" ++ n ++ " : Int)",size x,x ++ " < " ++ len place]

def window (v : VC) (a b place : String) :=
  v.extend [var a,var b]
    [a ++ " = (0 : Int)",size a,b ++ " = (2 : Int)",size b,a ++ " ≤ " ++ b,
     b ++ " ≤ " ++ len place]

def put : VC :=
  ⟨[binder "x0_a" "List Int",var "x0_b",var "x0_c",binder "x0_d" "List Int"],
   [slice "x0_a",bounds "x0_b",bounds "x0_c",slice "x0_d",
     len "x0_a" ++ " > (0 : Int)",len "x0_d" ++ " > (0 : Int)"]⟩

def left := atField "x0_p" "left"
def right := atField "x0_p" "right"
def fanBase : VC := ⟨[structureVar "x0_p"],[record "x0_p"]⟩
def fanWindow := window fanBase "t0_0" "t1_0" left
def fanItem := checkedIndex fanWindow "t2_0" "2" left
def fanCall := window fanItem "t3_0" "t4_0" right

def relayFirst : VC :=
  ⟨["x0_p","x0_other","cw0_0","x1_p"].map structureVar ++ [var "t0_0",structureVar "x2_p"],
   [record "x0_p",record "x0_other",record "cw0_0","x1_p = cw0_0",
    "t0_0 = x1_p.f_right.f_flag",bounds "t0_0",
    "x2_p = ({ x1_p with f_left := { x1_p.f_left with f_flag := t0_0 } })",record "x2_p"]⟩

def relayUpdated :=
  (checkedIndex relayFirst "t1_0" "0" (atField "x2_p" "right")).extend
    (var "t2_0" :: ["x3_p","cw6_0","x4_p"].map structureVar)
    ["t2_0 = x0_other.f_right.f_flag",bounds "t2_0",
     "x3_p = ({ x2_p with f_right := { x2_p.f_right with f_bytes := Makoto.Seq.update x2_p.f_right.f_bytes t1_0 t2_0 } })",
     record "x3_p",record "cw6_0","x4_p = cw6_0"]

def batch : VC := ⟨[binder "x0_p" "List MakotoPkg.m_main.T_Pair"],[Step.Print.typed "x0_p"]⟩
def dispatched := checkedIndex batch "t0_0" "1" "x0_p"

def render : Nat → String
  | 1 => put.render ("(0 : Int) < " ++ len "x0_a")
  | 2 => (checkedIndex put "t0_0" "0" "x0_a").render ("(0 : Int) < " ++ len "x0_d")
  | 3 => fanBase.render "(0 : Int) ≤ (2 : Int)"
  | 4 => fanBase.render ("(2 : Int) ≤ " ++ len left)
  | 5 => fanWindow.render ("(2 : Int) < " ++ len left)
  | 6 => fanItem.render "(0 : Int) ≤ (2 : Int)"
  | 7 => fanItem.render ("(2 : Int) ≤ " ++ len right)
  | 8 => fanCall.render "(t2_0 < t0_0) ∨ (t1_0 ≤ t2_0)"
  | 9 => fanCall.render (len ("(Makoto.V2.list_slice " ++ left ++ " t0_0 t1_0)") ++ " > (0 : Int)")
  | 10 => fanCall.render (len ("(Makoto.V2.list_slice " ++ right ++ " t3_0 t4_0)") ++ " > (0 : Int)")
  | 11 => relayFirst.render ("(0 : Int) < " ++ len (atField "x2_p" "right"))
  | 12 => relayUpdated.render ("(1 : Int) < " ++ len (atField "x4_p" "right"))
  | 13 => (checkedIndex relayUpdated "t3_0" "1" (atField "x4_p" "right")).render
      ("(2 : Int) < " ++ len (atField "x4_p" "left"))
  | 14 => batch.render ("(1 : Int) < " ++ len "x0_p")
  | 15 => dispatched.render ("(0 : Int) < " ++ len "x0_p")
  | 16 => (checkedIndex dispatched "t1_0" "0" "x0_p").render "t0_0 ≠ t1_0"
  | _ => ""

end Print

open Lean Elab Term in
elab "borrowFormula% " n:num : term => do
  let text := Print.render n.getNat
  let .ok stx := Parser.runParserCategory (← getEnv) `term text |
    throwError "invalid borrower statement"
  let formula ← elabType stx
  return mkApp2 (mkConst ``Step.Printed.mk) (mkStrLit text) formula

set_option linter.unusedVariables false in
def generated : List Step.Printed :=
  [borrowFormula% 1,
   borrowFormula% 2,
   borrowFormula% 3,
   borrowFormula% 4,
   borrowFormula% 5,
   borrowFormula% 6,
   borrowFormula% 7,
   borrowFormula% 8,
   borrowFormula% 9,
   borrowFormula% 10,
   borrowFormula% 11,
   borrowFormula% 12,
   borrowFormula% 13,
   borrowFormula% 14,
   borrowFormula% 15,
   borrowFormula% 16]

def claims : List Claim :=
  List.zipWith (fun n a => ⟨n.id,a.statement,a.formula⟩) borrower generated

theorem exactCount : claims.length = 16 := rfl
theorem originalType : All claims = Sequence.Claims.Obligations 1 := by core_refl

#print axioms exactCount
#print axioms originalType
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
