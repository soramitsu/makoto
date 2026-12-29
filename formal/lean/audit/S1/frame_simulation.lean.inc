import Lean
import FrameControls
import FrameAdmission

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  for mod in #[`FrameTransfer, `FrameDriver, `FrameContinuation, `FrameActions, `FrameLoops,
               `FrameSimulation, `FrameRefinement, `FrameControls, `FrameAdmission] do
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
  for key in #[`inputs, `writeback, `step, `within, `complete, `simulate, `refines, `atLimits,
               `source, `sound, `Controls.sample, `Controls.exactResult, `Controls.rejected,
               `Controls.noTick, `Controls.noDepth, `Controls.moved, `Admission.admit,
               `Admission.locals, `Admission.host, `Admission.production] do
    unless checked.contains (`NativeProof.Frames ++ key) do
      throwError "missing theorem NativeProof.Frames.{key}"
  logInfo m!"Audited {checked.size} theorem declarations."
