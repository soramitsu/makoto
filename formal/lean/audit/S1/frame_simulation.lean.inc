import Lean
import FrameSlotControls
import FrameSlotRelation
import FrameHeapControls
import FrameEventControls

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  for mod in #[`FrameTransfer, `FrameDriver, `FrameContinuation, `FrameActions, `FrameLoops,
               `FrameSimulation, `FrameRefinement, `FrameControls, `FrameAdmission,
               `FramePending, `FrameCursor, `FrameCharge, `FrameStep, `FrameExecution,
               `FrameCursorControls, `FrameSlot, `FrameSlotOps, `FrameSlotCalls, `FrameSlotDriver,
               `FrameSlotStep, `FrameSlotHistory, `FrameSlotControls, `FrameSlotReflection,
               `FrameSlotReverse, `FrameSlotExact, `FrameSlotEquivalence, `FrameSlotRelation,
               `FrameHeap, `FrameHeapOps, `FrameHeapAssignment, `FrameHeapRealization,
               `FrameHeapBind, `FrameHeapReturn, `FrameHeapExecution, `FrameHeapDriver,
               `FrameHeapLift, `FrameHeapPaths, `FrameHeapCounts, `FrameHeapControls,
               `FrameEventStack, `FrameEventDispatch, `FrameEventPass, `FrameEventHistory,
               `FrameEventControls] do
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
               `Admission.locals, `Admission.host, `Admission.production,
               `Cursor.bound, `Cursor.sparse, `Cursor.prefixRestore, `Cursor.suffix, `Cursor.depth,
               `Cursor.decreases, `Cursor.charged, `Cursor.returns, `Cursor.dispatch, `Cursor.advance, `Cursor.history,
               `Cursor.stable, `Cursor.bounded, `Cursor.fixed, `Cursor.fromStart,
               `Cursor.report, `Cursor.paths, `Cursor.production, `Cursor.sound,
               `Cursor.Controls.exact, `Cursor.Controls.uniform, `Cursor.Controls.short, `Cursor.Controls.limits,
               `Cursor.Controls.sparse, `Cursor.Controls.overwrite,
               `Storage.loaned, `Storage.taken, `Storage.copied, `Storage.evaluated,
               `Storage.assigned, `Storage.bounded, `Storage.bound, `Storage.resized,
               `Storage.truncated, `Storage.restored, `Storage.initial, `Storage.finished,
               `Storage.dispatch, `Storage.advance, `Storage.history, `Storage.agrees,
               `Storage.localSteps, `Storage.production, `Storage.sound, `Storage.Controls.returns,
               `Storage.Controls.detach, `Storage.Controls.transfer, `Storage.Controls.inactive,
               `Storage.Controls.count, `Storage.fetchView, `Storage.storeView, `Storage.argumentView,
               `Storage.writeView, `Storage.bindView, `Storage.rootsView, `Storage.finishView,
               `Storage.dispatchView, `Storage.stepView, `Storage.unavailable, `Storage.liftStep,
               `Storage.execution, `Storage.sameValues, `Storage.refused, `Storage.reconstruct,
               `Storage.complete, `Storage.equivalence, `Storage.recover, `Storage.recoverHistory,
               `Storage.recoverCalls, `Storage.Memory.Keeps.stack, `Storage.Memory.Free.write,
               `Storage.Memory.snapshot, `Storage.Memory.mutated, `Storage.Memory.extracted,
               `Storage.Memory.detaches, `Storage.Memory.exclusive, `Storage.Memory.assignment,
               `Storage.Memory.step, `Storage.Memory.unused, `Storage.Memory.realize,
               `Storage.Memory.protectedArgument, `Storage.Memory.bindSlots, `Storage.Memory.call,
               `Storage.Memory.restoreRead, `Storage.Memory.finishRead, `Storage.Memory.ret,
               `Storage.Memory.dispatch, `Storage.Memory.advance, `Storage.Memory.initialRead,
               `Storage.Memory.tagged, `Storage.Memory.bindExists, `Storage.Memory.dispatchExists,
               `Storage.Memory.transition, `Storage.Memory.projectedUnique, `Storage.Memory.blocked,
               `Storage.Memory.histories, `Storage.Memory.indexed,
               `Storage.Memory.delta, `Storage.Memory.sole, `Storage.Memory.copyOnWrite,
               `Storage.Memory.transferred, `Storage.Memory.cloned, `Storage.Memory.promoted,
               `Storage.Memory.detached, `Storage.Memory.Samples.count, `Storage.Memory.Samples.inPlace,
               `Storage.Memory.Samples.ownersAtStart, `Storage.Memory.Samples.choice,
               `Storage.Memory.Events.popped, `Storage.Memory.Events.noCallAtLimit,
               `Storage.Memory.Events.dispatch, `Storage.Memory.Events.split, `Storage.Memory.Events.one,
               `Storage.Memory.Events.transition, `Storage.Memory.Events.passes, `Storage.Memory.Events.returns,
               `Storage.Memory.Events.histories, `Storage.Memory.Events.indexed,
               `Storage.Memory.Events.Trials.path, `Storage.Memory.Events.Trials.count] do
    unless checked.contains (`NativeProof.Frames ++ key) do
      throwError "missing theorem NativeProof.Frames.{key}"
  logInfo m!"Audited {checked.size} theorem declarations."
