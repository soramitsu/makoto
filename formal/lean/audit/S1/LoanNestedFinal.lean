import LoanNestedBound
import LoanNestedClaims
import LoanNestedReplay
import LoanControlNestedVC

/-! Relate the checked release to the exact proposition types and to
the typed structured proof of execution over those same Core bytes. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined.Second
open NativeProof Windows
open Makoto.S1.CoreVC.Native
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open Structured
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

open Lean in
elab "publishedNestedClaims" : term => do
  unless source.length == 27 do throwError "expected 27 obligations"
  let group := fun pairs => String.intercalate " ∧\n"
    ((pairs : List (String × String)).map fun p => "(" ++ p.2 ++ ")")
  let text := "(" ++ group (source.take 16) ++ ") ∧ (" ++ group (source.drop 16) ++ ")"
  let .ok syntaxTree := Parser.runParserCategory (← getEnv) `term text |
    throwError "cannot parse the authenticated statements"
  Elab.Term.elabType syntaxTree

theorem all_statements : publishedNestedClaims := ⟨original,NestedReceipt.arithmetic⟩

def ArithmeticChecks : Prop :=
  ShortWire.verify 8192 sent17 scalar17.weights = some () ∧
  ShortWire.verify 8192 sent18 scalar18.weights = some () ∧
  ShortWire.verify 8192 sent19 scalar19.weights = some () ∧
  ShortWire.verify 8192 sent20 scalar20.weights = some () ∧
  ShortWire.verify 8192 sent21 scalar21.weights = some () ∧
  ShortWire.verify 8192 sent22 scalar22.weights = some () ∧
  ShortWire.verify 8192 sent23 scalar23.weights = some () ∧
  ShortWire.verify 8192 sent24 scalar24.weights = some () ∧
  ShortWire.verify 8192 sent25 scalar25.weights = some () ∧
  ShortWire.verify 8192 sent26 scalar26.weights = some () ∧
  ShortWire.verify 8192 sent27 scalar27.weights = some ()

theorem same_core : CoreBytes.Projected (Identity.pack dataCore) Schema.decode
    Structured.Nested.program := by
  rw [packed]
  exact Structured.Nested.projection

theorem closed_release :
    Bound16 ∧ ArithmeticChecks ∧ actualInventory ∧ NestedReceipt.suffix ∧
    CoreBytes.Projected (Identity.pack dataCore) Schema.decode Structured.Nested.program :=
  ⟨bound,⟨run17,run18,run19,run20,run21,run22,run23,run24,run25,run26,run27⟩,
    all_statements.1,all_statements.2,same_core⟩

theorem execution {p : Schema.Program} (read : CoreBytes.Projected (Identity.pack dataCore) Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (x y u v : Fixture.Row) (o : Nat → Choice) :
    Bound16 ∧ ArithmeticChecks ∧ actualInventory ∧ NestedReceipt.suffix ∧
    Good p 9 13 (argument n (rows x y u v)) (contract n (written x y u v)) o := by
  obtain ⟨loans,calls,first,last,src⟩ := closed_release
  cases src.unique read
  exact ⟨loans,calls,first,last,
    Structured.Nested.released Structured.Nested.projection fit x y u v o⟩

#print axioms all_statements
#print axioms same_core
#print axioms closed_release
#print axioms execution
end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined.Second
