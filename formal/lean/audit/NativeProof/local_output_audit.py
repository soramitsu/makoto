"""Check completed stdio lines against the five binary snapshots of each process."""


def source(name):
    reuse = "true" if name == "Reuse" else "false"
    return f"""import LocalOutputTrace
import LocalOutputPlan
namespace NativeProof.PlainCapture.{name}

def journal : List Nat := observerBytes% "{name}.lines"
def destinations : LocalProcess.Files :=
  ⟨observerBytes% "{name}.arenaLog", observerBytes% "{name}.searchLog",
   observerBytes% "{name}.replyLog", observerBytes% "{name}.sharedBytes",
   observerBytes% "{name}.lookupBytes"⟩

theorem submitted :
    LocalOutputTrace.check (LocalOutputPlan.schedule {reuse}) journal destinations = true := by
  decide +kernel

run_cmd checkNativeProofAxioms ``submitted

end NativeProof.PlainCapture.{name}
"""


def sources(directory, records):
    # The five files are the same disposable inputs used by the snapshot proofs.
    for name in ("System", "Reuse", "Fresh"):
        (directory / (name + ".lines")).write_bytes(records[name]["output_lines"])
        yield name + "Output", source(name)


def joined():
    """Check the same process, allocator choice, and actual binary destinations."""
    names = ("System", "Reuse", "Fresh")
    imports = "".join(f"import {name}Output\nimport {name}Snapshots\n" for name in names)
    result = "".join(f"""
namespace {name}

theorem completedLines : LocalOutput.Verified journal packedLogs observedRun := by
  have eq : destinations = packedLogs := by
    unfold destinations packedLogs
    rw [arenaLogExact, searchLogExact, replyLogExact, sharedBytesExact, lookupBytesExact]
  apply LocalOutput.verify process
  rw [← eq]
  exact submitted

run_cmd checkNativeProofAxioms ``completedLines

end {name}
""" for name in names)
    return (imports + "import LocalOutput\nnamespace NativeProof.PlainCapture\n" +
            result + "end NativeProof.PlainCapture\n")
