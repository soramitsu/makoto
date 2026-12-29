import Lean
import DataRankedNested
import DataRankedCombined
import DataRankedResidualCases
import DataRankedBytes
import DataRankedDigitCases
import DataRankedFiniteCases
import DataRankedAbsorbCases
import DataRankedBindingCases
import DataRankedIntervalCases
import DataRankedBooleanCases
import DataRankedSequentialCases
import DataRankedOrderedCases
import DataRankedPrefixPackage

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  let modules := #[`DataRankedMeaning, `DataRankedMeasure, `DataRankedCalls, `DataRankedGuard,
    `DataRankedVisit, `DataRankedScan, `DataRankedPackage, `DataRankedCases, `DataRankedNested,
    `DataRankedChain, `DataRankedWorkspace, `DataRankedExtension, `DataRankedCombined,
    `DataRankedSeeds, `DataRankedExtend, `DataRankedPrefix, `DataRankedFreedom,
    `DataRankedPrefixPackage, `DataRankedResidual, `DataRankedIndependent,
    `DataRankedResidualCases, `DataRankedBytes, `DataRankedRadix,
    `DataRankedDigits, `DataRankedDigitRead, `DataRankedFoundation, `DataRankedCompletion,
    `DataRankedClosed, `DataRankedDigitCases,
    `DataRankedFinite, `DataRankedFiniteIndex, `DataRankedCursor, `DataRankedMachine,
    `DataRankedFrame, `DataRankedLiteral, `DataRankedFiniteRows, `DataRankedFiniteFill,
    `DataRankedFinitePackage, `DataRankedFiniteCases,
    `DataRankedAbsorb, `DataRankedAbsorbRead, `DataRankedAbsorbEquation,
    `DataRankedAbsorbModel, `DataRankedAbsorbFill, `DataRankedAbsorbCases,
    `DataRankedBinding, `DataRankedBindingCases,
    `DataRankedTrajectory, `DataRankedHelper, `DataRankedInterval, `DataRankedIntervalEquation,
    `DataRankedIntervalModel, `DataRankedIntervalAgreement, `DataRankedSupply,
    `DataRankedIntervalFill, `DataRankedIntervalCases,
    `DataRankedPadded, `DataRankedPaddedModel, `DataRankedPositive, `DataRankedLeast,
    `DataRankedBooleanModel, `DataRankedBooleanFill, `DataRankedBooleanPrefix,
    `DataRankedBooleanCases, `DataRankedCountdown, `DataRankedPosition, `DataRankedWrite,
    `DataRankedArray, `DataRankedSequential, `DataRankedSequentialFill, `DataRankedSequentialCases,
    `DataRankedInvariant, `DataRankedVectors, `DataRankedVectorRead, `DataRankedIteration,
    `DataRankedVectorModel, `DataRankedRecord, `DataRankedRecordBody, `DataRankedRecordModel,
    `DataRankedOrdered, `DataRankedOrderedPackage, `DataRankedOrderedCases]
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
  for k in #[`follows, `unique, `bound, `shorter, `quotient, `subrange, `decreases,
             `lookup, `earlier, `Agree.descending,
             `comparedPositive, `lengthPositive, `positive, `Scope.pattern, `Scope.branch,
             `Agree.body, `Agree.args, `Agree.arms, `Agree.spread, `Agree.found, `Agree.scanMean, `controlled, `existsMeaning, `allGoals, `correct,
             `Controls.mutualCalls, `Controls.refused, `Controls.equations,
             `Controls.sequenceCalls, `Controls.badSlices, `Controls.nestedOK, `Controls.nestedRefused,
             `Chain.solves, `Chain.agree, `Workspace.first, `Workspace.second, `Workspace.equations,
             `Workspace.family, `Workspace.distinct, `Workspace.domain, `unordered,
             `Combined.existsMeaning, `Combined.agreement, `Combined.allGoals, `Combined.correct,
             `Chain.determinedBySeed, `Workspace.classify, `Workspace.complete,
             `Extend.follows, `Extend.unique, `Extend.scanned, `Prefix.extend, `Prefix.restrict,
             `Prefix.possible, `Prefix.freedom, `Prefix.realizes, `Prefix.allGoals, `Prefix.correct,
             `Extend.solved, `Extend.complete, `Extend.uniqueRest,
             `Residual.solved, `Residual.determined, `Residual.matchesModel, `Residual.necessary,
             `Residual.possible, `Residual.correct, `Independent.existsMeaning,
             `Independent.transfer, `Independent.unique, `Independent.follows,
             `Controls.reduced, `Controls.reducedPossible, `Controls.reducedRefusals,
             `Bytes.append, `Bytes.join, `Bytes.packed, `Bytes.readEq, `Bytes.unique,
             `Radix.solves, `Radix.unique, `Digits.solves, `Digits.unique, `Digits.equation,
             `Digits.valid, `Foundation.solved, `Foundation.determined, `Foundation.possible,
             `Foundation.independent, `Foundation.existsMeaning, `Foundation.correct,
             `Controls.decodeBoth, `Controls.allSolutions, `Controls.badDigits,
             `FiniteChain.compact, `FiniteChain.recurrence, `FiniteChain.solves, `FiniteChain.agree,
             `FiniteChain.Cursor.solvesBody, `FiniteChain.Cursor.forced, `FiniteChain.contained,
             `FiniteChain.equation3, `FiniteChain.equation2, `FiniteChain.supplied,
             `FiniteChain.frameAgreement, `FiniteChain.literalAgreement, `FiniteChain.solved,
             `FiniteChain.existsMeaning, `FiniteChain.completion, `FiniteChain.modeled, `FiniteChain.correct,
             `Controls.Finite.accepted, `Controls.Finite.modeled, `Controls.Finite.refused,
             `Absorb.below, `Absorb.solves, `Absorb.forced, `Absorb.advances,
             `Absorb.equation, `Absorb.agree, `Absorb.supplied,
             `Absorb.existsMeaning, `Absorb.modeled, `Absorb.correct,
             `Controls.Absorbing.complete, `Controls.Absorbing.equations, `Controls.Absorbing.bad,
             `markedSmaller, `lowered, `extendLimits, `Scope.letBound,
             `Controls.Bindings.namedCalls, `Controls.Bindings.refused,
             `FiniteChain.extendsPath, `FiniteChain.Link.solvesBody,
             `Helpers.firstAgrees, `Helpers.supplied, `Helpers.bounded, `Helpers.forced,
             `Interval.bounded, `Interval.equation, `Interval.supplied, `Interval.agree,
             `Supply.merge, `Supply.modeled, `Supply.correct,
             `Interval.existsMeaning, `Interval.modeled, `Interval.correct,
             `Controls.Endpoints.complete, `Controls.Endpoints.equations, `Controls.Endpoints.refused,
             `Padded.equation, `Padded.supplied, `Padded.existsMeaning, `Padded.modeled,
             `Positive.mono, `Positive.equal, `Positive.fixed, `Positive.monotone,
             `Positive.equation, `Positive.keeps, `Positive.solved, `Positive.leastTruth,
             `Positive.solve, `Positive.modeled, `Positive.correct,
             `Positive.restrict, `Positive.extend, `Positive.possible,
             `Controls.Booleans.recognized, `Controls.Booleans.forwardSolved,
             `Controls.Booleans.altered, `Controls.Booleans.complete, `Controls.Booleans.equations,
             `Controls.Booleans.extendsBase, `Controls.Booleans.refused,
             `Countdown.Rule.solves, `Countdown.Rule.forced, `Countdown.Position.get,
             `Countdown.stop, `Countdown.descend, `Countdown.stable, `Countdown.stays,
             `Countdown.step, `Countdown.equation, `Countdown.admits, `Countdown.agree,
             `Sequential.step, `Sequential.fill, `Sequential.sound, `Sequential.joined,
             `Sequential.solve, `Sequential.modeled, `Sequential.correct,
             `Controls.Writes.complete, `Controls.Writes.equations, `Controls.Writes.refused,
             `Countdown.Invariant.finite, `Countdown.Invariant.path, `Countdown.Invariant.solves,
             `Vectors.entry, `Vectors.build, `Vectors.retrieve, `Vectors.add32, `Vectors.add64,
             `Vectors.member, `Vectors.bind, `Vectors.bounded,
             `Iteration.equation, `Iteration.works, `Iteration.admits, `Iteration.solve,
             `Records.available, `Records.output, `Records.writes,
             `Records.bounded, `Records.selected, `Records.closed, `Records.works,
             `Ordered.step, `Ordered.install, `Ordered.modeled, `Ordered.correct,
             `Controls.Ordered.complete, `Controls.Ordered.equations, `Controls.Ordered.refused] do
    unless checked.contains (`Makoto.S1.Raw.Full.Goal.Ranked ++ k) do
      throwError "missing ranked specification theorem {k}"
  logInfo m!"Audited {checked.size} theorem declarations in {modules.size} ranked specification modules."
