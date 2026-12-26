import DataScalarExamples
import OctetComplete
import EscapeComplete

/-! Require both the executable and the example answers for each decoded
    reader package. The example lists come from Core. -/
namespace Makoto.S1.Raw.Full.Goal.ExampleGoals.Scalar.Readers
open Schema Package Cert
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536

theorem octetExamples : declarations Octet.program = true := by cbv
theorem escapeExamples : declarations Escape.program = true := by cbv

theorem octetAccepted : Scalar.verifyAt (Guarded.replay Steps.checker) 256 Octet.core Octet.rows =
    some Octet.program := by
  simp [Scalar.verifyAt,Octet.packageAccepted,octetExamples,guard]

theorem escapeAccepted : Scalar.verifyAt Escape.hypothesis 256 Escape.core Escape.rows =
    some Escape.program := by
  simp [Scalar.verifyAt,Escape.accepted,escapeExamples,guard]

theorem octet [Meaning] : (∀ q, Represents Octet.core q ↔ q = Octet.program) ∧
    Package.Correct Octet.program ∧ Scalar.Verified Octet.program ∧
    Octet.program.specFns = [] ∧ Octet.program.lemmas = [] :=
  Scalar.correct octetAccepted

theorem escape [Meaning] : (∀ q, Represents Escape.core q ↔ q = Escape.program) ∧
    Package.Correct Escape.program ∧ Scalar.Verified Escape.program ∧
    Escape.program.specFns = [] ∧ Escape.program.lemmas = [] :=
  Scalar.correct escapeAccepted

def reversed (p : Program) : Bool :=
  p.examples.all fun e => !check p {e with positive := !e.positive}

theorem refused : reversed Octet.program = true ∧ reversed Escape.program = true ∧
    evaluate (.not (.var (.free 0 .Bool))) = none ∧
    evaluate (.not (.app 0 .nil)) = none ∧
    evaluate (.not (.word .add 8 false (.int 0) (.int 0))) = none := by cbv

#print axioms octet
#print axioms escape
#print axioms refused
end Makoto.S1.Raw.Full.Goal.ExampleGoals.Scalar.Readers
