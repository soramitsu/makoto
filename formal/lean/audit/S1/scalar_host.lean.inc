import Lean
import ScalarHostControls
import ScalarHostStructured

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  for mod in #[`ScalarHostMatrices, `ScalarHostReceipt, `ScalarHostVerifier,
               `ScalarHostBoundary, `ScalarHostSeries, `ScalarHostRelease, `ScalarHostEntry,
               `ScalarHostStructured, `ScalarHostControls] do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    let some data := env.header.moduleData[i]? | throwError "missing declarations in {mod}"
    let before := checked.size
    for decl in data.constants do
      match decl with
      | .axiomInfo a => throwError "unexpected assumption {a.name} in {mod}"
      | .thmInfo t =>
        for dep in ← collectAxioms t.name do
          unless allowed.contains dep do throwError "{t.name} depends on {dep}"
        checked := checked.push t.name
      | _ => pure ()
    if checked.size == before then throwError "no theorems in {mod}"
  for key in #[`matrix, `aligned, `enough, `lengthMismatch, `rejected, `transport,
               `decodeRequired, `preparationRequired, `selectorRequired, `originalIdentity,
               `received, `verified, `noEmpty, `noZeroColumns, `noRagged, `noMissingWeights,
               `noEmptyReceipt, `compared, `equivalent, `noAgreement, `missingRows,
               `sameCompilation, `series, `certified, `matchingCount, `noPlan,
               `sound, `total, `failed, `repeated, `entryTotal, `structuredTotal,
               `exactCall, `selected, `noneSelected, `sign, `twoCalls, `swapped,
               `missing, `trailing, `wrongOutcome, `falseVerdict, `errorVerdict] do
    unless checked.contains (`Makoto.S1.ScalarHost ++ key) do
      throwError "missing theorem Makoto.S1.ScalarHost.{key}"
  logInfo m!"Audited {checked.size} theorem declarations in nine scalar host modules."
