import Lean

namespace Norito.Crc16
open Lean

/-- Audit all theorem dependencies pulled in by an independent CRC proof. -/
def checkProofPolicy (names : List Name) : Elab.Command.CommandElabM Unit := do
  for name in names do
    let env ← getEnv
    unless env.contains name do throwError "missing proof {name}"
    for dep in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do
        throwError "{name} depends on disallowed dependency {dep}"
end Norito.Crc16
