import HeaderWordStore
import ArchivedHeaderWordStore
open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo original) := env.find? `ArchivedHeaderWordStore.normal | throwError "missing archive"
  let some (.thmInfo replacement) := env.find? `HeaderWordStore.normal | throwError "missing replacement"
  let same ← Elab.Command.liftTermElabM <| Meta.isDefEq original.type replacement.type
  unless same do throwError "the word-store theorem changed type"
example (cap val j : BitVec 64) (old : BitVec 8) :
    HeaderWordStore.run cap val j old = ArchivedHeaderWordStore.run cap val j old := rfl
