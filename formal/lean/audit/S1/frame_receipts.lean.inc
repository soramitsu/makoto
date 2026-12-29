import Lean
import FrameReceiptEvents

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  for mod in #[`FrameReceiptWidth, `FrameReceiptInput, `FrameReceiptUnique,
               `FrameReceiptCoverage, `FrameReceiptExecution, `FrameReceiptEvents] do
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
  for key in #[`widths, `recovered, `individual, `series, `complete, `unique, `sameReceipt,
               `sameSeries, `exactInput, `callbacks, `equivalent, `original, `deterministic,
               `reports, `correct, `batch, `observation, `reconstruct, `hostRelease,
               `observedHost, `realization, `generated, `budget, `uniqueTicks, `anyHeap,
               `callback, `sourcePaths, `sourceRelease, `submitted, `pathCorrect] do
    unless checked.contains (`Makoto.S1.ScalarHost.Intake ++ key) do
      throwError "missing theorem Makoto.S1.ScalarHost.Intake.{key}"
  logInfo m!"Audited {checked.size} theorem declarations in six verifier input modules."
