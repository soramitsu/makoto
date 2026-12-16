"""Replay raw header observations and rejected rows in the same address space as the transfers."""
import plain_audit
from retry_c import require


def image(frame, group):
    table, tick, before, writes, end, after = frame
    return f"⟨{table}, {tick}, {group(before)}, {group(writes)}, {end}, {group(after)}⟩"


def observation(name, record, group):
    captured = ",\n    ".join(image(row, group) for row in record["headers"])
    return f"""
namespace {name}

def tableBase : Nat := {record["tables"][0]}
def headers : List HeaderTrace.Capture := [
    {captured}]

theorem headerCheck : HeaderTrace.check tableBase calls frames transfers headers = true :=
  by decide +kernel

theorem boundCheck : HeaderBinding.check calls (headers.map HeaderTrace.Capture.after) = true :=
  by decide +kernel

theorem disjointCheck : HeaderDisjoint.apart tableBase calls cleanup transfers = true :=
  by decide +kernel

theorem headerStores : HeaderTrace.Verified tableBase calls frames transfers headers :=
  HeaderTrace.verify headerCheck

theorem headerOwners : HeaderBinding.Verified calls (headers.map HeaderTrace.Capture.after) :=
  HeaderBinding.verify boundCheck

run_cmd do
  checkNativeProofAxioms ``headerCheck
  checkNativeProofAxioms ``boundCheck
  checkNativeProofAxioms ``disjointCheck
  checkNativeProofAxioms ``headerStores
  checkNativeProofAxioms ``headerOwners

end {name}
"""


LAYOUTS = ("System", "Reuse", "Fresh")


def source(records, group):
    return ("import TransferCapture\nimport HeaderTrace\nimport HeaderDisjoint\nimport HeaderBinding\n"
            "namespace NativeProof.PlainCapture\n" +
            "".join(observation(name, records[name], group) for name in LAYOUTS) +
            "end NativeProof.PlainCapture\n")


def order(records, group):
    # Python has already compared the three address-free sequences.
    # Submit a complete sequence and each rejected permutation to Lean.
    raw = records["Fresh"]["markers"]
    bad = records["Fresh"]["reordered"]
    require(len(bad) == 5, "missing log controls")
    require(all(records[name]["markers"] == raw for name in LAYOUTS), "different log projections")
    chunks = [f"""import HeaderOrder
namespace NativeProof.OrderCapture
open HeaderOrder (Mark expected)

def original : List Mark := {group(raw)}

theorem correct : original = expected := by decide +kernel
run_cmd checkNativeProofAxioms ``correct
"""]
    for i, changed in enumerate(bad, 1):
        chunks.append(f"""
def mutated{i} : List Mark := {group(changed)}
theorem reject{i} : mutated{i} ≠ expected := by decide +kernel
run_cmd checkNativeProofAxioms ``reject{i}
""")
    return "".join(chunks) + "\nend NativeProof.OrderCapture\n"


def execution():
    proofs = "".join(f"""
namespace {name}

theorem joined :
    HeaderExecution.Verified tableBase calls cleanup frames transfers headers samples :=
  HeaderExecution.verify headerCheck disjointCheck physical headerOwners

theorem headerReads : HeaderSearch.Verified tableBase calls frames transfers headers :=
  HeaderSearch.verify joined searches origins keySources

theorem removalWindows : HeaderErase.Verified tableBase calls frames transfers headers :=
  HeaderErase.verify headerStores liveRanges searches

theorem handoffs : HeaderHandoff.Verified tableBase calls frames transfers headers :=
  HeaderHandoff.verify joined liveRanges

theorem chronology : HeaderOrder.trace calls cleanup transfers headers = HeaderOrder.expected :=
  by decide +kernel

run_cmd do
  checkNativeProofAxioms ``joined
  checkNativeProofAxioms ``headerReads
  checkNativeProofAxioms ``removalWindows
  checkNativeProofAxioms ``handoffs
  checkNativeProofAxioms ``chronology
end {name}
""" for name in LAYOUTS)
    return ("import HeaderCapture\nimport HeaderSearch\nimport HeaderHandoff\nimport HeaderOrder\n"
            "namespace NativeProof.PlainCapture\n" +
            proofs + "end NativeProof.PlainCapture\n")


def controls(negatives, overlaps, encode_events, group):
    require(len(negatives) == 19, "missing header controls")
    require(len(overlaps) == 4, "missing overlap controls")
    chunks = ["""import HeaderTrace
import HeaderDisjoint

namespace NativeProof.HeaderControls

def accept (n : Nat) (events : List Arena.Event) (f : PlainTrace.Frame)
    (data : List TransferRange.Sample) (c : HeaderTrace.Capture) : Bool :=
  match HeaderPlan.plan[n]?, HeaderTrace.callers[n]? with
  | some e, some k => HeaderTrace.test f.table e k events f data c
  | _, _ => false
"""]
    for i, (record, n, fixed, bad) in enumerate(negatives, 1):
        keys = ("tables", "queries", "searches", "ticks", "order", "probes", "reads")
        frame = plain_audit.frame(*(record[key][n-1] for key in keys))
        events = encode_events(record["calls"][n-1])
        data = group(record["transfers"][n-1])
        chunks.append(f"""
def probe{i} := accept {n-1} {events} {frame} {data}

theorem changed{i} :
    probe{i} {image(fixed, group)} = true ∧
    probe{i} {image(bad, group)} = false := by decide +kernel

run_cmd checkNativeProofAxioms ``changed{i}
""")
    for i, (table, fixed, bad) in enumerate(overlaps, 1):
        chunks.append(f"""
theorem overlap{i} :
    HeaderDisjoint.apart {table} [] [] [{group(fixed)}] = true ∧
    HeaderDisjoint.apart {table} [] [] [{group(bad)}] = false := by decide +kernel

run_cmd checkNativeProofAxioms ``overlap{i}
""")
    return "".join(chunks) + "\nend NativeProof.HeaderControls\n"
