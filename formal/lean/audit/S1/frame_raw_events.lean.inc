import FrameVectorExact
import FrameRawRecords

/-! Instantiate the ordinary word and event semantics on the pinned
    program. This also covers all recorded calls directly, including
    rejected input shapes and both Boolean answers. -/

namespace NativeProof.Frames.Raw.Pinned
open RuntimeTrace RuntimeEntry TypeErasure RuntimeRefinement Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

theorem eventCoverage {calls : Calls} :
    Raw.Events.covered actualTyped typed8 calls ↔ Raw.covered actualTyped typed8 calls :=
  Raw.Events.equivalent table checkedTypes8 abi8

theorem eventRefinement {calls : Calls} (ok : Raw.Events.Observations actualTyped typed8 calls) :
    Refines actualTyped 8 calls :=
  Raw.Events.refines table rfl abi8 ok

open Observed

theorem trialWidths : ∀ r ∈ trials, Raw.Events.Words r.cells r.weights r.columns := by
  simp [trials,negative,cancellation,Raw.Events.Words]
  all_goals decide

theorem trialPath (h : Heap) {r : Observation} (mem : r ∈ trials) :
    ∃ iters ≤ Cursor.budget, ∃ h' s, Path Raw.Events.primitive actualTyped iters
      (initial h typed8 (params r.cells r.weights r.columns))
      ⟨h',.returned r.ticks (.flag r.answer) s⟩ :=
  (Raw.Events.wordResult h table checkedTypes8 abi8 (trialWidths _ mem)).mp (replayed mem)

theorem trialReports {r : Observation} (mem : r ∈ trials) :
    ∃ report, RuntimeMachine.invoke actualTyped (2*maxSteps+1) maxDepth maxSteps 8
        (params r.cells r.weights r.columns) none = some report ∧
      report.verdict = r.answer ∧ report.steps = r.ticks := by
  let h : Heap := ⟨fun _ => .flag false,fun _ => .flag false⟩
  obtain ⟨_,_,_,_,go⟩ := trialPath h mem
  exact Raw.Events.report table rfl abi8 (trialWidths _ mem) go

theorem trialRefinement : Refines actualTyped 8 (calls trials) := by
  intro c w n yes
  obtain ⟨r,mem,rfl,rfl,rfl,result⟩ := yes
  have accepted : r.answer = true := by
    cases eq : r.answer with
    | false => rw [eq] at result; cases result
    | true => rfl
  obtain ⟨report,ran,answer,_⟩ := trialReports mem
  exact ⟨_,_,_,report,ran,answer.trans accepted⟩

theorem vectorCriterion {calls : Calls} :
    Vector.tested actualTyped typed8 calls ↔ Raw.covered actualTyped typed8 calls :=
  Vector.criterion table checkedTypes8 abi8

theorem vectorTrials {r : Observation} (mem : r ∈ trials) :
    Vector.compute actualTyped typed8 r.cells r.weights r.columns = some (r.ticks,r.answer) :=
  (Vector.compare table checkedTypes8 abi8 (trialWidths _ mem)).trans (replayed mem)

run_cmd do
  checkNativeProofAxioms ``vectorCriterion
  checkNativeProofAxioms ``vectorTrials
  checkNativeProofAxioms ``eventCoverage
  checkNativeProofAxioms ``eventRefinement
  checkNativeProofAxioms ``trialPath
  checkNativeProofAxioms ``trialReports
  checkNativeProofAxioms ``trialRefinement

end NativeProof.Frames.Raw.Pinned
