import Lean

open Lean in
def checkNativeProofAxioms (n : Name) : Elab.Command.CommandElabM Unit := do
  for a in ← collectAxioms n do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected assumption {a} in {n}"
