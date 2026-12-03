import Makoto.Crc64
import Makoto.Crc64Fold
import Makoto.NativeLoops
import Makoto.Utf8
import Makoto.Utf8Swar
import Makoto.Utf8Pairs
import Lean

/-! Require every theorem in the native optimization modules to satisfy the
    bootstrap proof policy, including its transitive proof dependencies. -/
open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  for moduleName in #[`Makoto.Crc64, `Makoto.Crc64Fold, `Makoto.NativeLoops, `Makoto.Utf8,
      `Makoto.Utf8Swar, `Makoto.Utf8Lookup, `Makoto.Utf8Pairs] do
    let some index := env.getModuleIdx? moduleName | throwError "missing module {moduleName}"
    let some data := env.header.moduleData[index]? | throwError "no declarations for {moduleName}"
    let theorems := data.constants.filterMap fun info =>
      match info with
      | .thmInfo t => some t.name
      | _ => none
    if theorems.isEmpty then throwError "no theorems found in {moduleName}"
    for name in theorems do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed dependency {axiomName}"
