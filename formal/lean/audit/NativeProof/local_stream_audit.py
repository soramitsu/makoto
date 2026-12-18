"""Replay stdout, stderr and plain.search against the same process's ownership and search proofs."""
from local_wire_audit import numerals
from retry_c import require


def source(name, record):
    # The slab starts at the first grant. The allocator using fresh slots
    # omits the preamble, as does the system allocator.
    base = f"some {record['calls'][0][0][2]}" if name == "Reuse" else "none"
    return f"""import PlainExecution
import LocalStreams
import LocalReplyWire
namespace NativeProof.PlainCapture.{name}

def arenaLog : List Nat := {numerals(record["arena_bytes"])}
def searchLog : List Nat := {numerals(record["search_bytes"])}
def arenaBase : Option Nat := {base}
def replyLog : List Nat := {numerals(record["reply_bytes"])}

theorem arenaChecked :
    LocalStreams.allocation arenaLog arenaBase calls cleanup samples = true := by decide +kernel

theorem searchChecked :
    LocalStreams.searches searchLog frames answers = true := by decide +kernel

theorem replies : LocalReplyWire.Verified replyLog :=
  LocalReplyWire.verify (by decide +kernel)

theorem streams :
    LocalStreams.Verified arenaLog searchLog arenaBase calls cleanup samples frames answers :=
  LocalStreams.verify arenaChecked searchChecked replay descriptors origins

run_cmd do
  checkNativeProofAxioms ``arenaChecked
  checkNativeProofAxioms ``searchChecked
  checkNativeProofAxioms ``replies
  checkNativeProofAxioms ``streams

end NativeProof.PlainCapture.{name}
"""


def sources(records):
    names = ("System", "Reuse", "Fresh")
    require(set(records) == set(names), "missing process log")
    for name in names:
        yield name + "Streams", source(name, records[name])


def joined():
    """Tie the five readers to one set of per-process declarations."""
    names = ("System", "Reuse", "Fresh")
    imports = "".join(f"import {name}Streams\n" for name in names)
    proofs = "".join(f"""
namespace {name}

def packedLogs : LocalProcess.Files :=
  ⟨arenaLog, searchLog, replyLog, sharedBytes, lookupBytes⟩

def observedRun : LocalProcess.Run :=
  ⟨arenaBase, calls, cleanup, samples, frames, answers, headers, locals, transfers, releases⟩

theorem process : LocalProcess.Verified packedLogs observedRun :=
  LocalProcess.verify (f := packedLogs) (r := observedRun) streams replies recovered

run_cmd checkNativeProofAxioms ``process

end {name}
""" for name in names)
    return (imports + "import WireDecoding\nimport LocalProcess\nnamespace NativeProof.PlainCapture\n" +
            proofs + "end NativeProof.PlainCapture\n")


def snapshots(directory, records):
    """Keep unmodified binary snapshots beside the disposable proof inputs."""
    for name in ("System", "Reuse", "Fresh"):
        record = records[name]
        outputs = (record["arena_bytes"], record["search_bytes"], record["reply_bytes"], *record["wire"])
        fields = ("arenaLog", "searchLog", "replyLog", "sharedBytes", "lookupBytes")
        checks = []
        for field, raw in zip(fields, outputs, strict=True):
            path = directory / f"{name}.{field}"
            path.write_bytes(raw)
            checks.append(f"""theorem {field}Exact : observerBytes% "{path.name}" = {field} := by rfl
run_cmd checkNativeProofAxioms ``{field}Exact
""")
        yield name + "Snapshots", ("import ProcessDecoding\nimport LocalTransport\n" +
            f"namespace NativeProof.PlainCapture.{name}\n\n" + "\n".join(checks) +
            f"\nend NativeProof.PlainCapture.{name}\n")
