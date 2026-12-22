import LoanCounterValid
import LoanCounterLiteral
import LoanWeightsChecked

/-! The two groups of judgments use distinct translations. The second
group is obtained from the actual eight files even though the earlier
scalar proofs are in the import closure. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
open Makoto.S1.Bridge.LoanGoals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

def LastEight : Prop :=
  LoanWeights.Verified CoreVC.Native.Example.kernel
    (evidence.drop 16) (certificates.drop 16) combined

theorem lastEight : LastEight := LoanWeights.suffix

theorem published : actualInventory ∧ Literal.Published :=
  ⟨original,Literal.from_receipts (LoanWeights.Verified.sound lastEight)⟩

/- Parse the literal text supplied by the caller. The checked term must
inhabit this type as well as the proof library's predicate. The groups
are bracketed as in the two constituent theorems. -/
open Lean in
def parsePublished (sourceText : List (String × String)) : Elab.Term.TermElabM Expr := do
  unless sourceText.length == 24 do throwError "expected 24 obligations"
  let group := fun pairs => String.intercalate " ∧\n"
    ((pairs : List (String × String)).map fun p => "(" ++ p.2 ++ ")")
  let text := "(" ++ group (sourceText.take 16) ++ ") ∧ (" ++ group (sourceText.drop 16) ++ ")"
  let .ok syntaxTree := Parser.runParserCategory (← getEnv) `term text |
    throwError "cannot parse the authenticated statements"
  Elab.Term.elabType syntaxTree

#print axioms lastEight
#print axioms published
end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
