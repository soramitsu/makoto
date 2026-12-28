import FrameWordRange
REPLACEMENT
open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo original) := env.find? `FrameWordRange.normal | throwError "missing archive"
  let some (.thmInfo replacement) := env.find? `KernelFrameWordRange.normal | throwError "missing replacement"
  let same ← Elab.Command.liftTermElabM <| Meta.isDefEq original.type replacement.type
  unless same do throwError "the variable-offset word theorem changed type"
example (cap off val j : BitVec 64) (old : BitVec 8) :
    FrameWordRange.run cap off val j old = KernelFrameWordRange.run cap off val j old := rfl
