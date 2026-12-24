import LoanLoopsReceiptPaired

/-! A source printer for the dispatch, byte decrement and return schema.
The printer never consumes statement text or names from an inventory. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000


inductive Rule where
  | overflow | result
  deriving DecidableEq

namespace Print

def both (a b : String) := "(" ++ a ++ ") ∧ (" ++ b ++ ")"
def field (x y : String) := "(" ++ x ++ ".f_" ++ y ++ ")"
def len (x : String) := "(Makoto.Seq.len " ++ x ++ ")"
def get (x i : String) := "(Makoto.Seq.get " ++ x ++ " " ++ i ++ ")"

def bounds (x : String) := both ("(0 : Int) ≤ " ++ x) (x ++ " ≤ (255 : Int)")

def array (x i size : String) (term : String → String) :=
  let k := "(" ++ size ++ " : Int)"
  both (len x ++ " = " ++ k) ("∀ " ++ i ++ " : Int, ((0 : Int) ≤ " ++ i ++ ") → ((" ++
    i ++ " < " ++ k ++ ") → (" ++ term (get x i) ++ "))")

def row (x : String) := both (array (field x "bytes") "w1" "6" bounds)
    (bounds (field x "flag"))

def pair (x : String) := both (row (field x "left")) (row (field x "right"))
def typed (x : String) := array x "w0" "2" pair

def assignments : List String :=
  [bounds "x0_x",typed "x0_p","x0_x > (0 : Int)",typed "cw0_0",
    len "cw0_0" ++ " = " ++ len "x0_p","x1_p = cw0_0"]

def binder (x ty : String) := "(" ++ x ++ " : " ++ ty ++ ")"
def vars := binder "x0_x" "Int" :: ["x0_p","cw0_0","x1_p"].map
  (fun x => binder x "List MakotoPkg.m_main.T_Pair")

def print (names ps : List String) (conclusion : String) :=
  let args := String.intercalate " " names
  let left := String.join <| ps.zipIdx.map fun (q,i) =>
    binder ("h" ++ toString (i+1)) q ++ " →\n  "
  "∀ " ++ args ++ ",\n  " ++ left ++ conclusion

def diff := "(x0_x - (1 : Int))"
def equality := "t0_0 = " ++ diff

def render : Rule → String
  | .overflow => print vars assignments (bounds diff)
  | .result => print (vars ++ [binder "t0_0" "Int"])
      (assignments ++ [equality,bounds "t0_0"]) equality

end Print

def Pairs (p : List T_Pair) := Makoto.Seq.len p = 2 ∧
    ∀ i : Int, 0 ≤ i → i < 2 → ValidPair (Makoto.Seq.get p i)

def Obligation : Rule → Prop
  | .overflow => ∀ (x : Int) (p c q : List T_Pair),
      Octet x → Pairs p → x > 0 → Pairs c →
      Makoto.Seq.len c = Makoto.Seq.len p → q = c → Octet (x-1)
  | .result => ∀ (x : Int) (p c q : List T_Pair) (y : Int),
      Octet x → Pairs p → x > 0 → Pairs c →
      Makoto.Seq.len c = Makoto.Seq.len p → q = c →
      y = x-1 → Octet y → y = x-1

structure Printed where
  statement : String
  formula : Prop

open Lean Elab Term in
elab "stepFormula% " n:str : term => do
  let kind ← match n.getString with
    | "overflow" => pure Rule.overflow
    | "result" => pure Rule.result
    | _ => throwError "unsupported helper rule"
  let env ← getEnv
  let .ok stx := Parser.runParserCategory env `term (Print.render kind) |
    throwError "invalid helper statement"
  let formula ← elabType stx
  return mkApp2 (mkConst ``Printed.mk) (mkStrLit (Print.render kind)) formula

def generated : Rule → Printed
  | .overflow => stepFormula% "overflow"
  | .result => stepFormula% "result"

def Form (r : Rule) := (generated r).formula

theorem elaborated (r : Rule) : Form r = Obligation r := by cases r <;> rfl

#print axioms elaborated
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
