import Lean
import FrameVectorTrace
import FrameVectorOriginGuard
import FrameVectorReadAliases
import FrameVectorReadReplay
import FrameRawCases
import FrameRawProjection
import FrameRawRecords
import FrameRawEventTrials
import FrameFlatControls
import FrameFlatPinned

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  let required := #[`audit.NativeProof.RuntimeOperators, `audit.NativeProof.RuntimeRaw,
               `FrameRawTypes, `FrameRawArguments, `FrameRawValue, `FrameRawStack, `FrameRawStep,
               `FrameRawDriver, `FrameRawHistory, `FrameRawLimit, `FrameRawCases, `FrameRawPinned,
               `FrameRawObserved, `FrameRawRecords, `FrameRawProjection,
               `FrameRawEventStep, `FrameRawEventHistory, `FrameRawEventWords, `FrameRawEventTrials,
               `FrameVectorSlots, `FrameVectorArgs, `FrameVectorIssue, `FrameVectorPass,
               `FrameVectorRun, `FrameVectorAcquire, `FrameVectorEnabled, `FrameVectorExact,
               `FrameVectorTrace, `FrameVectorOriginSlots, `FrameVectorOriginCall,
               `FrameVectorOriginEvents, `FrameVectorOriginGuard,
               `FrameVectorReadParts, `FrameVectorReadStack, `FrameVectorReadEvents,
               `FrameVectorReadAliases, `FrameVectorReadExact, `FrameVectorReadReplay,
               `FrameFlatCode, `FrameFlatMachine, `FrameFlatSimulation, `FrameFlatStorage,
               `FrameFlatExact, `FrameFlatOrigin, `FrameFlatTrace, `FrameFlatReplay,
               `FrameFlatControls, `FrameFlatPinned]
  let scalar := (env.getModuleIdx? `FrameRawScalar).isSome
  let mods := if scalar then required ++ #[`FrameRawScalar, `FrameRawCommands, `FrameRawPackage,
    `FrameRawRelease] else required
  for mod in mods do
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
  for key in #[`binaryFits, `loadFits, `evalFits, `representable, `projection, `extended,
               `arguments, `waiting, `restored, `first, `resumed, `called, `dispatch, `preserved,
               `expression, `step, `move, `history, `equivalent, `agrees, `production, `sound,
               `completed, `replay, `fixed, `bounded, `Cases.returns, `Cases.short,
               `Cases.nested, `Cases.overflow, `Cases.underflow, `Cases.shift, `Cases.zero,
               `Cases.stale, `Cases.wrong, `Pinned.table, `Pinned.rejected,
               `Pinned.acceptance, `Pinned.replay, `Pinned.production, `Pinned.sound,
               `execution, `independent, `exactVerdict, `generate, `observedReport, `histories,
               `Events.compatible, `Events.signal, `Events.paths, `Events.boundedRun, `Events.generated,
               `Events.equivalent, `Events.wordResult, `Events.report, `Events.refines, `Events.restricted,
               `Pinned.eventCoverage, `Pinned.eventRefinement, `Pinned.trialWidths, `Pinned.trialPath,
               `Pinned.trialReports, `Pinned.trialRefinement, `Pinned.vectorCriterion,
               `Pinned.vectorTrials] do
    unless checked.contains (`NativeProof.Frames.Raw ++ key) do
      throwError "missing theorem NativeProof.Frames.Raw.{key}"
  for key in #[`copied, `modified, `assigned, `bound, `issued, `advanced, `path, `report, `refines,
               `canBind, `enabled, `projected, `exactRun, `exactWords, `independent, `equivalent,
               `compare, `criterion, `Trace.path, `Trace.result, `Trace.emitted, `Trace.matched] do
    unless checked.contains (`NativeProof.Frames.Vector ++ key) do
      throwError "missing theorem NativeProof.Frames.Vector.{key}"
  for key in #[`copied, `updated, `assigned, `acquired, `bound, `restored, `issued, `handled,
               `step, `history, `reached, `classification, `absent, `ordinary, `frames, `observed] do
    unless checked.contains (`NativeProof.Frames.Storage.Memory.Origin ++ key) do
      throwError "missing theorem NativeProof.Frames.Storage.Memory.Origin.{key}"
  for key in #[`sequence, `link, `cursor, `value, `slot, `frame, `fields, `stack, `suffix, `typed,
               `reflect, `emitted, `observed, `sameNumber, `stable, `invariant,
               `Faithful.many, `faithfulFrame, `canonical, `truncation, `sameView, `modelRow,
               `accepted, `acceptsRow, `collected, `recover, `faithful, `unique, `verdict, `criterion] do
    unless checked.contains (`NativeProof.Frames.Vector.Readback ++ key) do
      throwError "missing theorem NativeProof.Frames.Vector.Readback.{key}"
  for key in #[`unique, `histories, `reported, `sent, `unlisted, `reversed, `arrayView, `check,
               `replayed, `unchanged, `covered, `storage, `accepted, `observed, `cancels, `twoColumns,
               `refutes, `faithful] do
    unless checked.contains (`NativeProof.Frames.Observed ++ key) do
      throwError "missing theorem NativeProof.Frames.Observed.{key}"
  for key in #[`size, `round, `fork, `entry, `Sits.next, `longer, `unique, `blocked, `dispatch,
               `follow, `runs, `executed, `computed, `carried, `lent, `returned, `settled, `detached,
               `stated, `stepped, `ran, `finals, `exact, `settledBy, `independent, `report, `refines,
               `compare, `criterion, `properStep, `Tracks.step, `Tracks.typed, `Ready.step, `Ready.start,
               `holders, `sameNumber, `canonical, `truncation, `sameView, `readBack, `invariant,
               `accepted, `acceptsRow, `collected, `ranRows, `recover, `faithful, `onlyRows,
               `verdictRows, `replayed, `Controls.sameValues, `Controls.sameCases, `Controls.count,
               `Controls.copyOnWrite, `Pinned.verdicts, `Pinned.coverage, `Pinned.logs,
               `Pinned.refinement, `Pinned.trials] do
    unless checked.contains (`NativeProof.Frames.Flat ++ key) do
      throwError "missing theorem NativeProof.Frames.Flat.{key}"
  if scalar then
    for key in #[`ordered, `observed, `checked, `replay, `certificate, `schedule_iff, `release, `trace,
                 `count, `unchanged, `derived, `required, `exactness, `reports, `projected,
                 `correct, `entryCorrect,
                 `structuredCorrect] do
      unless checked.contains (`Makoto.S1.ScalarHost.Execution ++ key) do
        throwError "missing theorem Makoto.S1.ScalarHost.Execution.{key}"
  logInfo m!"Audited {checked.size} theorem declarations in {mods.size} source and frame modules."
