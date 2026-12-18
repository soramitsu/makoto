"""Replay the local-copy graph against the same process as the bucket and release checks."""
import plain_audit
from retry_c import require


def controls(rejected, events, group):
    require(len(rejected) == 31, "missing local controls")
    chunks = ["""import LocalTrace

namespace NativeProof.LocalControls

def accept (n : Nat) (earlier : ArenaTrace.Groups) (es : List Arena.Event) (frame : PlainTrace.Frame)
    (ops : LocalPorts.Data) (xs : LocalPorts.Samples) : Bool :=
  match Arena.run Arena.empty earlier.flatten, LocalPlan.plan[n]? with
  | some s, some r => LocalTrace.test s es r frame ops xs
  | _, _ => false
"""]
    for i, (record, n, fixed, bad) in enumerate(rejected, 1):
        keys = ("tables", "queries", "searches", "ticks", "order", "probes", "reads")
        frame = plain_audit.frame(*(record[key][n-1] for key in keys))
        past = ",\n    ".join(map(events, record["calls"][:n-1]))
        chunks.append(f"""
def probe{i} := accept {n-1} [{past}] {events(record["calls"][n-1])}
  {frame} {group(record["transfers"][n-1])}

theorem changed{i} :
    probe{i} {group(fixed)} = true ∧ probe{i} {group(bad)} = false := by decide +kernel

run_cmd checkNativeProofAxioms ``changed{i}
""")
    return "".join(chunks) + "\nend NativeProof.LocalControls\n"


LAYOUTS = ("System", "Reuse", "Fresh")


def source(records, groups):
    body = "".join(f"""
namespace {name}

def locals : List LocalPorts.Samples := {groups(records[name]["locals"])}

theorem copies : LocalTrace.check calls frames transfers locals = true := by decide +kernel

theorem dropped : LocalDrop.check locals releases = true := by decide +kernel

theorem routed : LocalTrace.Verified calls frames transfers locals :=
  LocalTrace.verify copies

theorem released : LocalDrop.Bound calls cleanup locals releases :=
  LocalDrop.bind (LocalDrop.verify dropped) liveFrees

theorem callerKeys :
    LocalKeys.Verified tableBase calls frames transfers headers (locals.map LocalPorts.argument) :=
  LocalKeys.verify headerReads (LocalTrace.appends routed) searches transferCheck liveFields

run_cmd do
  checkNativeProofAxioms ``copies
  checkNativeProofAxioms ``dropped
  checkNativeProofAxioms ``routed
  checkNativeProofAxioms ``released
  checkNativeProofAxioms ``callerKeys

end {name}
""" for name in LAYOUTS)
    return ("import JoinedCapture\nimport LocalTrace\nimport LocalDrop\nnamespace NativeProof.PlainCapture\n" +
            body + "end NativeProof.PlainCapture\n")


def execution():
    body = "".join(f"""
namespace {name}

theorem returned : LocalReply.Verified calls transfers locals :=
  LocalReply.verify routed searches transferCheck liveFields physical

theorem provenance : LocalIdentity.check calls transfers = true := by decide +kernel

theorem original : LocalIdentity.Verified calls transfers locals :=
  LocalIdentity.verify routed returned accepted provenance

theorem mostRecent : LocalLatest.check calls transfers = true := by decide +kernel

theorem byKey : LocalLatest.Verified calls transfers locals :=
  LocalLatest.verify original mostRecent

theorem redirected : LocalLatest.controls calls transfers = true := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``mostRecent
  checkNativeProofAxioms ``byKey
  checkNativeProofAxioms ``redirected
  checkNativeProofAxioms ``returned
  checkNativeProofAxioms ``provenance
  checkNativeProofAxioms ``original

end {name}
""" for name in LAYOUTS)
    return ("import LocalCapture\nimport LocalLatest\nnamespace NativeProof.PlainCapture\n" +
            body + "end NativeProof.PlainCapture\n")


def scopes():
    body = "".join(f"""
namespace {name}

theorem separated : LocalScope.Verified calls frames transfers locals :=
  LocalScope.verify routed

run_cmd checkNativeProofAxioms ``separated

end {name}
""" for name in LAYOUTS)
    return ("import LocalCapture\nimport LocalScope\nnamespace NativeProof.PlainCapture\n" +
            body + "end NativeProof.PlainCapture\n")


def assignments():
    body = "".join(f"""
namespace {name}

theorem computed : LocalAssign.Verified calls frames transfers locals :=
  LocalAssign.verify routed

run_cmd checkNativeProofAxioms ``computed

end {name}
""" for name in LAYOUTS)
    return ("import LocalCapture\nimport LocalAssign\nnamespace NativeProof.PlainCapture\n" +
            body + "end NativeProof.PlainCapture\n")


def branches(records):
    # Retain the actual ordered guard stream for each process. Timing and
    # interleaving with local observations are checked before splitting it.
    body = "".join(f"""
namespace {name}

def branches : List LocalControl.Guards := {records[name]["guards"]!r}

theorem sourceFlags : LocalFlags.Verified frames headers :=
  LocalFlags.verify decisions.2 headerStores

theorem branchTrace : branches = LocalBranch.log := by decide +kernel

theorem selected : LocalSelection.Verified frames headers transfers locals branches :=
  LocalSelection.verify sourceFlags routed (by decide +kernel) branchTrace

run_cmd do
  checkNativeProofAxioms ``sourceFlags
  checkNativeProofAxioms ``branchTrace
  checkNativeProofAxioms ``selected

end {name}
""" for name in LAYOUTS)
    return ("import LocalCapture\nimport LocalSelection\nnamespace NativeProof.PlainCapture\n" +
            body + "end NativeProof.PlainCapture\n")


def interleaving(records):
    def render(row):
        return "[" + ", ".join(f".test {i} {b}" if i else f".sample {b}" for i, b in row) + "]"

    rows = records["System"]["interleave"]
    require(all(records[name]["interleave"] == rows for name in LAYOUTS), "different descriptor order")
    captured = ",\n    ".join(map(render, rows))
    changed = rows[15].copy()
    pos = changed.index((7, 1))
    require(changed[pos+1] == (0, 23), "review guarded field")
    changed[pos], changed[pos+1] = changed[pos+1], changed[pos]
    return f"""import LocalInterleave
namespace NativeProof.GuardOrder
open LocalInterleave (Order decisions sites schedule)

def captured : List Order := [
    {captured}]

theorem ordered : captured.map some = schedule := by decide +kernel

-- The same decisions and the same reads in the wrong relative order.
def late : Order := {render(changed)}

theorem moved :
    let original := captured[15]?.getD []
    decisions late = decisions original ∧ sites late = sites original ∧
    schedule[15]? ≠ some (some late) := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``ordered
  checkNativeProofAxioms ``moved

end NativeProof.GuardOrder
"""
