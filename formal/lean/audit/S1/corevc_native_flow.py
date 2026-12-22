"""Connect the loop and recursion example proofs to ordered native evidence."""
import core_vc_loop
import core_vc_rec
import corevc_native as base

# The theorem at the top of each example quantifies over every byte input.
# Keep that theorem and its proof identical in the two independent audits.
TABLES = {
    "loop": (core_vc_loop, "Count", "Loop", 6, ("all_inputs", "unique_result", "boundaries")),
    "rec": (core_vc_rec, "Climb", "Rec", 7, ("components_checked", "all_inputs", "small_depths")),
}


def observed(program, raw, info):
    module, name, _, _, _ = TABLES[program]
    return module.witness(name, raw, info)


def complete(program, n):
    module, name, family, count, claims = TABLES[program]
    if count != n:
        raise ValueError("wrong native goal count")
    ns = module.BASE + "." + name
    imports = "".join(f"import CoreVCNativeGoal{i}\n" for i in range(n))
    receipts = base.ARR(f"Goal{i}.receipt" for i in range(n))
    proof = base.chain([f"Goal{i}.certified" for i in range(n)])
    example = (base.HERE / f"CoreVC{family}Example.lean").read_text()
    first = f"import CoreVC{family}Statements\n"
    if not example.startswith(first):
        raise ValueError("review the statement proof import")
    # Only the proof of 'checked' changes. Do not import the alternate
    # derivation from source statements, even indirectly.
    body = example.removeprefix(first).removeprefix("import CoreVCLoopOutcomes\n")
    checks = [base.NS + ".Example." + key for key in (
        "checked_all", "inventory", "incomplete", "swapped", "changedBase", "changedBytes")]
    checks += [ns + "." + key for key in ("checked", *claims)]
    audit = "".join(f"run_cmd checkNativeProofAxioms `{key}\n" for key in checks)
    return imports + f"""import CoreVCNativeObserved
import CoreVCNativeInventory
namespace {base.NS}.Example
open Bridge {ns} Windows NativeProof EvidenceReplay
set_option maxRecDepth 131072
set_option maxHeartbeats 60000000
def receipts : List Receipt := {receipts}
theorem checked_all : Each (Certified kernel base) observed.goals receipts := {proof}
theorem inventory :
    observed.goals.length = receipts.length ∧ (receipts.map Receipt.bytes).Nodup ∧
      (receipts.map Receipt.bytes).mapM identityOf = some (sequenceOf base observed.goals receipts) :=
  ledger ({module.BASE}.accepted_iff.mp matched).2 checked_all

theorem incomplete : ¬ Each (Certified kernel base) observed.goals receipts.tail :=
  missing (by decide +kernel)

theorem swapped (tail : List Receipt) :
    ¬ Each (Certified kernel base) observed.goals (Goal1.receipt :: Goal0.receipt :: tail) := by
  intro wrong
  have first : Certified kernel base Goal0.goal Goal1.receipt := position wrong 0 rfl rfl
  have impossible : Goal0.goal.id ≠ Goal1.goal.id := by decide +kernel
  exact impossible (reused first Goal1.certified rfl).1

theorem changedBase (other : Bytes) (bad : other ≠ base) :
    ¬ Each (Certified kernel other) observed.goals receipts := by
  intro wrong
  have first : Certified kernel other Goal0.goal Goal0.receipt := position wrong 0 rfl rfl
  exact bad (reused first Goal0.certified rfl).2.1

theorem changedBytes : replay kernel base Goal0.goal
    {{Goal0.receipt with bytes := Goal0.receipt.bytes ++ [32]}} Goal0.input = none := trailing _
end {base.NS}.Example

namespace {ns}
open Bridge Windows
theorem checked : ∀ q, CoreBytes.Projected raw Schema.decode q → Checked q 32 :=
  {module.BASE}.from_bytes projected matched (Native.all_valid Native.Example.checked_all)
#print axioms checked
end {ns}

{body}
{audit}"""


def generate(work, tool, harness, program):
    module, _, _, n, _ = TABLES[program]
    return base.generate_table(work, tool, harness, module.SOURCE.read_bytes(), n,
                               lambda raw, info: observed(program, raw, info),
                               lambda count: complete(program, count))
