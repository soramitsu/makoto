import Lean
import DataRankedCases

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  let modules := #[`DataRankedMeaning, `DataRankedCalls, `DataRankedScan, `DataRankedPackage,
    `DataRankedCases]
  for m in modules do
    let some i := env.getModuleIdx? m | throwError "missing module {m}"
    let some data := env.header.moduleData[i]? | throwError "missing declarations for {m}"
    let before := checked.size
    for decl in data.constants do
      match decl with
      | .axiomInfo a => throwError "unexpected assumption {a.name} in {m}"
      | .thmInfo t =>
        for dep in ← collectAxioms t.name do
          unless allowed.contains dep do throwError "{t.name} depends on {dep}"
        checked := checked.push t.name
      | _ => pure ()
    if checked.size == before then throwError "no theorems in {m}"
  for k in #[`follows, `unique, `lookup, `decreases, `earlier, `Agree.descending,
             `positive, `Agree.scanMean, `controlled, `existsMeaning, `allGoals, `correct,
             `Controls.mutualCalls, `Controls.refused, `Controls.equations] do
    unless checked.contains (`Makoto.S1.Raw.Full.Goal.Ranked ++ k) do
      throwError "missing ranked specification theorem {k}"
  logInfo m!"Audited {checked.size} theorem declarations in {modules.size} ranked specification modules."
