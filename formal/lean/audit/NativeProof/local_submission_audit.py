"""Link the individual C submissions to the same process's five decoded table outputs."""

from retry_c import require

NAMES = ("System", "Reuse", "Fresh")


def source(name):
    # Keep the 13,000-operation lists as data, without compiling the lists
    # to code. The parser builds blocks of 512 to bound the term depth.
    total = 13045 + int(name == "Reuse")
    return f"""import LocalSubmissionRead
set_option maxRecDepth 65536
namespace NativeProof.PlainCapture.{name}

noncomputable def callsRead : List Nat := stdioCalls% "{name}.submissions"
noncomputable def hooksRead : List Nat := stdioHooks% "{name}.submissions"

theorem hooksExact : hooksRead = callsRead := by rfl
theorem operationCount : callsRead.length = {total} := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``hooksExact
  checkNativeProofAxioms ``operationCount

end NativeProof.PlainCapture.{name}
"""


def recorded(name):
    return f"""import {name}Submissions
import {name}Output
import LocalSubmission

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
namespace NativeProof.PlainCapture.{name}

theorem submissionsRouted :
    LocalOutputRoute.check (callsRead.map LocalSubmissionRead.route) = true := by
  decide +kernel

theorem assembled :
    LocalSubmissionLines.check callsRead LocalSubmissionLines.empty journal = true := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``submissionsRouted
  checkNativeProofAxioms ``assembled

end NativeProof.PlainCapture.{name}
"""


def canonical(name):
    return f"""import {name}Submissions
import LocalSubmissionCanonical

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
namespace NativeProof.PlainCapture.{name}

theorem validWords : callsRead.all LocalSubmissionCanonical.good = true := by
  decide +kernel

run_cmd checkNativeProofAxioms ``validWords

end NativeProof.PlainCapture.{name}
"""


def sources(directory, records):
    require(set(records) == set(NAMES), "incomplete stdio layouts")
    for name in NAMES:
        (directory / (name + ".submissions")).write_bytes(records[name]["submissions"])
        yield name + "Submissions", source(name)
        yield name + "Recorded", recorded(name)
        yield name + "Canonical", canonical(name)


def joined():
    imports = "".join(f"import {name}Recorded\nimport {name}Canonical\n" for name in NAMES)
    proofs = "".join(f"""
namespace {name}

theorem faithful : LocalSubmission.Verified callsRead hooksRead journal packedLogs observedRun :=
  LocalSubmission.verify hooksExact submissionsRouted assembled completedLines

theorem faithfulFields {{n : Nat}} (hit : n ∈ hooksRead) :
    (LocalSubmissionWord.fields n).Valid ∧ LocalSubmissionWord.word (LocalSubmissionWord.fields n) = n ∧
    ∀ other : LocalSubmissionWord.Fields, other.Valid → LocalSubmissionWord.word other = n →
      other = LocalSubmissionWord.fields n :=
  LocalSubmissionCanonical.atCall faithful validWords hit

theorem faithfulBytes (d : Nat) (hd : d ∈ [65,80,82,84,76]) :
    LocalSubmissionBytes.submitted d hooksRead =
      LocalWire.bytes (LocalOutputBuffer.file d packedLogs) :=
  LocalSubmissionBytes.delivered faithful validWords d hd

run_cmd do
  checkNativeProofAxioms ``faithful
  checkNativeProofAxioms ``faithfulFields
  checkNativeProofAxioms ``faithfulBytes

end {name}
""" for name in NAMES)
    return (imports + "import OutputDecoding\nimport LocalSubmissionBytes\nnamespace NativeProof.PlainCapture\n" +
            proofs + "end NativeProof.PlainCapture\n")
