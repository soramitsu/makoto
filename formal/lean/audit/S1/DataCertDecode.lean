import DataCertSteps

/-! The Core file of the package is the program of the instance. The kernel of
    Lean evaluates the decoder on all bytes of the file. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Steps
open Schema NativeProof
set_option autoImplicit false
set_option maxRecDepth 65536
set_option linter.unusedSectionVars false

variable [Meaning]

theorem decoded : decode core = some program := by evaluate

#print axioms decoded
end Makoto.S1.Raw.Full.Goal.Cert.Steps
