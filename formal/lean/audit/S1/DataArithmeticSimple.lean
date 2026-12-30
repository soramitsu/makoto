import DataArithmeticBase
import HostMixedReceiptAgreement
import HostMixedReceiptMidpoint
import HostMixedReceiptOption
import HostMixedReceiptSequence

/-! Use the semantic rules for concrete expressions, equalities and
    sequence lengths on the regenerated claim. No serialized file is read. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def simple (rounds : Nat) (g : Obligation) : Bool :=
  check rounds g || Receipts.Consequences.prove g || Receipts.Limits.prove g ||
    Receipts.Agreement.discharge g

variable {p : Schema.Program} {g : Obligation} {rounds : Nat}

theorem simpleValid [Meaning] (ok : simple rounds g = true) : g.Valid p := by
  simp only [simple,Bool.or_eq_true] at ok
  rcases ok with ((base | evaluated) | mid) | equality
  · exact valid base
  · exact Receipts.Consequences.valid evaluated
  · exact Receipts.Limits.valid mid
  exact Receipts.Agreement.discharged equality

#print axioms simpleValid
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
