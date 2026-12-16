"""Submit the observed C evaluations and their positions to the kernel."""
import local_timeline
from retry_c import require


def common(records, key):
    data = records["System"][key]
    require(all(records[name][key] == data for name in ("Reuse", "Fresh")), f"layouts disagree on {key}")
    return data


def predicate(records, changed):
    rows = common(records, "predicate")
    marks = common(records, "predicate_positions")
    return f"""import LocalPredicateOrder
namespace NativeProof.PredicateCapture

def observed : LocalEvaluation.Rows := {rows!r}

def positions : List LocalPredicateOrder.Mark := {marks!r}

def edited : LocalEvaluation.Rows := {changed!r}

theorem matched : LocalPredicateOrder.check positions observed = true := by decide +kernel

theorem verified : LocalPredicateOrder.Verified positions observed :=
  LocalPredicateOrder.verify matched

theorem repeated :
    edited = observed.map LocalEvaluation.repeatEmpty ∧ LocalEvaluation.check edited = false := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``matched
  checkNativeProofAxioms ``verified
  checkNativeProofAxioms ``repeated

end NativeProof.PredicateCapture
"""


def timeline(records, group):
    rows = common(records, "timeline")
    markers = group(common(records, "markers"))
    tests = common(records, "limits")
    order = common(records, "limit_order")
    observed = ",\n    ".join("["+", ".join(map(local_timeline.marker, line))+"]" for line in rows)
    return f"""import LocalClock
import LocalWindows
namespace NativeProof.TimelineCapture
open LocalTimeline (Line Rows schedule direct)

def observed : Rows := [
    {observed}]

def headerLog : List HeaderOrder.Mark := {markers}

def tests : List (List LocalCapacity.Probe) := {tests!r}

def order : List (List LocalLimitOrder.Event) := {order!r}

theorem matched : observed = schedule := by decide +kernel

theorem projections :
    LocalTimeline.transferLog observed = headerLog ∧
    LocalTimeline.locals (observed.take 35) = order ∧
    LocalTimeline.tests (observed.take 35) = tests := by decide +kernel

theorem windows : (observed.take 35).all (LocalWindows.walk none) = true := by
  rw [matched, LocalTimeline.schedule,
    List.take_left' (show direct.length = 35 from LocalTimeline.counts.1)]
  exact LocalWindows.checked

theorem clocks :
    List.zipWith LocalClock.observed LocalClock.starts observed =
      ReleaseSite.intended.map (List.map LocalClock.grant) := by
  rw [matched]
  exact LocalClock.clock.2.2

run_cmd do
  checkNativeProofAxioms ``matched
  checkNativeProofAxioms ``projections
  checkNativeProofAxioms ``windows
  checkNativeProofAxioms ``clocks

end NativeProof.TimelineCapture
"""


def phases(records):
    phases = common(records, "phases")
    return f"""import LocalSequence
import PredicateCapture
import TimelineCapture
namespace NativeProof.PhaseCapture
open LocalPredicateOrder (Item tags stream)

def phases : LocalPhase.Rows := {phases!r}

theorem measured : phases = LocalPhase.expected := by decide +kernel

theorem lookupOrder (xs : List Item)
    (letters : tags xs = phases.flatten.filterMap LocalPhase.ordinary)
    (places : LocalPredicateOrder.positions 0 xs = PredicateCapture.positions) : xs = stream :=
  PredicateCapture.verified.order xs
    (letters.trans (by rw [measured]; exact LocalPhase.coverage.2.2.2.1)) places

theorem sequence :
    LocalSequence.Verified phases TimelineCapture.observed PredicateCapture.observed :=
  LocalSequence.verify measured TimelineCapture.matched PredicateCapture.verified.evaluation

theorem changed {{i j : Nat}} {{ms : LocalTimeline.Line}} {{a b : LocalTimeline.Mark}}
    (here : TimelineCapture.observed[i]? = some ms) (pair : ((a,b),j) ∈ LocalSwap.pairs ms) :
    TimelineCapture.observed.set i (LocalSwap.flipped ms a b j) ≠ LocalTimeline.schedule :=
  LocalSequence.reject TimelineCapture.matched here pair

run_cmd do
  checkNativeProofAxioms ``measured
  checkNativeProofAxioms ``lookupOrder
  checkNativeProofAxioms ``sequence
  checkNativeProofAxioms ``changed

end NativeProof.PhaseCapture
"""
