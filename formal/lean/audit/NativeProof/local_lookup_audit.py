"""Join the caller and generated decisions in the same disposable Lean project."""
from retry_c import require

LAYOUTS = ("System", "Reuse", "Fresh")


def observation(row):
    steps, candidates, slot, length, cap, stop, hit, grows, target = row
    require(hit in (0, 1) and grows in (0, 1), "invalid caller decision")
    return (f"⟨{steps!r}, {candidates!r}, {slot}, {length}, {cap}, {stop}, "
            f"{str(bool(hit)).lower()}, {str(bool(grows)).lower()}, {target}⟩")


def source(records):
    rows = records["System"]["lookup"]
    tests = records["System"]["limits"]
    for key in LAYOUTS:
        require(records[key]["lookup"] == rows and records[key]["limits"] == tests,
                "different caller or condition observations across layouts")
    captured = ",\n    ".join(map(observation, rows))
    body = "".join(f"""
namespace {name}

theorem probesMatch : limitTests = LocalLimits.expected locals := by decide +kernel

theorem bounded : LocalLimits.Verified calls cleanup locals releases limitTests :=
  LocalLimits.verify (LocalDrop.verify dropped) released probesMatch

theorem linked : LocalCallTrace.Verified tableBase frames headers transfers locals
    branches limitTests lookups :=
  LocalCallTrace.verify decisions.2 headerStores selected bounded callerMatches

run_cmd do
  checkNativeProofAxioms ``probesMatch
  checkNativeProofAxioms ``bounded
  checkNativeProofAxioms ``linked

end {name}
""" for name in LAYOUTS)
    return f"""import LocalBranches
import LocalCallTrace
namespace NativeProof.PlainCapture

def lookups : List LocalCaller.Observation := [
    {captured}]

def limitTests : List (List LocalCapacity.Probe) := {tests!r}

theorem callerMatches : lookups = LocalCaller.plan := by decide +kernel

run_cmd checkNativeProofAxioms ``callerMatches
{body}
end NativeProof.PlainCapture
"""


def operands(records):
    # The argument addresses and search frames must belong to one process.
    body = "".join(f"""
namespace {name}

def argumentsToCompare : LocalOperands.Calls := {records[name]["comparisons"]!r}

theorem compareMatch : LocalOperands.check frames argumentsToCompare = true := by decide +kernel

theorem comparisonTrace : LocalOperands.Verified frames argumentsToCompare :=
  LocalOperands.verify compareMatch

theorem reversedArguments :
    LocalOperands.check frames (argumentsToCompare.map (List.map LocalOperands.swap)) = false :=
  by decide +kernel

run_cmd do
  checkNativeProofAxioms ``compareMatch
  checkNativeProofAxioms ``comparisonTrace
  checkNativeProofAxioms ``reversedArguments

end {name}
""" for name in LAYOUTS)
    return ("import PlainCapture\nimport LocalOperands\nnamespace NativeProof.PlainCapture\n" +
            body + "end NativeProof.PlainCapture\n")


def order(records):
    rows = records["System"]["limit_order"]
    tests = records["System"]["limits"]
    for key in LAYOUTS:
        require(records[key]["limit_order"] == rows and records[key]["limits"] == tests,
                "different limit order across layouts")
    changed = rows[3].copy()
    j = changed.index((31, 1))
    require(changed[j+1] == (0, 9), "review replacement order control")
    changed[j], changed[j+1] = changed[j+1], changed[j]
    return f"""import LocalLimitOrder
namespace NativeProof.LimitOrderCapture
open LocalLimitOrder (Event base limits check)

def stream : List (List Event) := {rows!r}
def tests : List (List LocalCapacity.Probe) := {tests!r}

theorem matched : check stream tests = true := by decide +kernel

theorem ordered : LocalLimitOrder.Verified stream tests := LocalLimitOrder.verify matched

def late : List Event := {changed!r}

theorem moved :
    let original := stream[3]?.getD []
    base late = base original ∧ limits late = limits original ∧
    check (stream.set 3 late) tests = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``matched
  checkNativeProofAxioms ``ordered
  checkNativeProofAxioms ``moved

end NativeProof.LimitOrderCapture
"""


def edits(swapped, stops, bounds):
    """Keep the actual changed arguments, exits and generated tests."""
    import plain_audit
    return f"""import LocalOperands
import LocalLookupPlan
namespace NativeProof.LookupEdits
open LocalCaller (Observation plan)

def frames : List PlainTrace.Frame := {plain_audit.frames(swapped)}
def reversedCalls : LocalOperands.Calls := {swapped["comparisons"]!r}
def exits : List (Nat × Nat) := {stops!r}
def actual : List (List LocalCapacity.Probe) := {bounds!r}

theorem arguments :
    LocalOperands.check frames reversedCalls = false ∧
    LocalOperands.check frames (reversedCalls.map (List.map LocalOperands.swap)) = true := by
  decide +kernel

def finish (o : Observation) := (o.stop, if o.hit then 1 else 0)

theorem cursors :
    exits = plan.map (fun o => finish (LocalLookupPlan.overshoot o)) ∧
    exits ≠ plan.map finish ∧ exits.map Prod.snd = (plan.map finish).map Prod.snd := by
  decide +kernel

def fallback (p : LocalCapacity.Probe) : LocalCapacity.Probe :=
  let (site, i, n, _) := p
  if site = 31 then (site, i, n, if i ≥ n then 1 else 0) else p

theorem replacements :
    actual = LocalLimits.plan.map (List.map fallback) ∧ actual ≠ LocalLimits.plan ∧
    actual.flatten.countP (fun p => p.1 == 31 && p.2.2.2 == 0) = 6 := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``arguments
  checkNativeProofAxioms ``cursors
  checkNativeProofAxioms ``replacements

end NativeProof.LookupEdits
"""
