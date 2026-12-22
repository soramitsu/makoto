"""Check typed verification conditions after Core groups consecutive counter instructions."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_nested_flow as flow
import loan_nested_sparse as sparse

machine, nested, check = flow.machine, flow.nested, flow.check
counter, loop, digest = nested.counter, nested.control.loop, flow.digest
HERE = Path(__file__).resolve().parent
NS = nested.control.STRUCTURED + "Nested.Canonical"
FIXTURE = "LoanCanonical.mkt"
ARCHIVE = "903b1f8afdb817112d44b77014a9d64f888749797b1a3ec613eb65444b7b7fb6"
TRACE = "f78a5d373cff04229026c4e2bb36524ddeece4eb476ba54c82cdac64fd1b76ea"


def validate(folder):
    return counter.validate(folder, archive=ARCHIVE, fixture=FIXTURE, total=29)


def verify(data):
    return counter.check_trace(data, trace=TRACE,
                               counts=lambda n: (88, 10) if n == 0 else (42 + 139*n, 5 + 17*n))


def claims(folder, previous):
    """Use exact statement syntax from the release. No arithmetic witness generation."""
    info, old = (json.loads((root / "inventory.json").read_bytes())["goals"]
                 for root in (folder, previous))
    check(len(info) == 29 and info[:16] == old[:16] and
          (folder / "definitions.txt").read_bytes() == (previous / "definitions.txt").read_bytes(),
          "borrower declarations or goals differ")
    text = f"""import LoanNestedUsed
namespace {NS}.Release
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem unreachable_arm {{k : Int}} {{b c : Bool}} (first : b = decide (k > 0)) (yes : b = true)
    (second : c = decide (k > 0)) (no : c = false) : False := by
  rw [first] at yes
  rw [second,yes] at no
  contradiction

def borrower : Prop :=
  """
    text += " ∧\n  ".join("(" + g["statement"] + ")" for g in info[:16]) + "\n"
    for j, goal in enumerate(info[16:], 17):
        binders = [*goal["binders"], *("h" + str(k+1) for k in range(len(goal["hyps"])))]
        text += f"""
def claim{j} : Prop := {goal["statement"]}

theorem proof{j} : claim{j} := by
  unfold claim{j}
  intro {" ".join(binders)}
"""
        if j in (23, 24):
            text += "  exact (unreachable_arm h31 h32 h37 h38).elim\n"
        elif j == 18:
            text += "  exact h34 h32\n"
        elif j in (20, 27):
            text += "  rw [h14] at h15\n  simp at h15\n  omega\n"
        elif j == 29:
            text += "  exact h7\n"
        else:
            if j == 21:
                text += "  rw [h14] at h15\n  simp at h15\n"
            text += "  omega\n"
    text += "\ndef scalar := " + " ∧ ".join(f"claim{i}" for i in range(17, 30)) + "\n"
    names = ",".join(f"proof{i}" for i in range(17, 30))
    text += f"""
theorem inventory : borrower ∧ scalar :=
  ⟨Sequence.Certificates.Link.Combined.Second.bound.accepted,{names}⟩

#print axioms inventory
end {NS}.Release
"""
    return text


def data(folder):
    raw = (folder / "core.json").read_bytes()
    return f"""import LoanCanonicalWitness
namespace {NS}.Release
open NativeProof Windows
open Steps
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def tree : CoreJson.J := {machine.scalar.base.production.tree(json.loads(raw))}
def actual : Schema.Program := (Schema.decode tree).getD ⟨"",[],[],[],[],[],[],[],none⟩
def fragment : Fragment := .seq .dispatch (.choose .innerLoop .resume)

theorem encoded : CoreBytes.encode 256 tree = some bytes := by decide +kernel
theorem received : Schema.decode tree = some actual := by core_refl
theorem projected : CoreBytes.Projected bytes Schema.decode actual := ⟨256,tree,encoded,received⟩
theorem linked : Interface actual := ⟨by core_refl,by core_refl⟩
theorem layout : Structured.layout actual 9 = some (extent 3) := by core_refl
theorem parsed : decode actual 9 16 = some (counter fragment) := by core_refl

#print axioms projected
#print axioms linked
#print axioms layout
#print axioms parsed
end {NS}.Release
"""


PIN = "776d742d99a2d781326d509187c2cc527bfc8ce15521a4315bf2a1049a3c0454"
VM = "LoanCanonicalVM.lean"
MODULES = ["LoanCanonical" + name for name in (
    "Code", "Syntax", "Join", "Typed", "Witness", "Infinite", "Claims",
    "Paths", "Data", "Release", "Controls")]
TARGETS = """single combine same compose branch rearrange group inside normalized consume block decoded
fresh original inner_loop sequence_ok choice_ok family previous checked typed valid substitution
fresh_slots present layout_ok services_ok parsed realizable earlier grouped length distinct unbounded
Release.unreachable_arm Release.inventory Release.live Release.prepare Release.resume Release.leave
Release.turn Release.rules Release.encoded Release.received Release.projected Release.linked
Release.layout Release.parsed Release.declared_count Release.declared_step Release.entry_guard
Release.returns_value Release.runs Release.release Release.actual_result Samples.branch
Samples.old_shape Samples.wrong_guard Samples.malformed Samples.short_layout Samples.zero_step""".split()
TARGETS.extend("Release.proof" + str(i) for i in range(17, 30))


def provenance(folder):
    return dict(tool=counter.COMPILER, observer=counter.OBSERVER, release=validate(folder / "release"),
                trace=verify((folder / "rust.json").read_bytes()),
                refused=[name for _, _, name in nested.MUTATIONS] + ["O0804"])


def produce(out, compiler, observer):
    check(not out.exists(), "choose a fresh production directory")
    out.mkdir()
    with TemporaryDirectory(prefix="canonical-loan-") as tmp:
        work = Path(tmp).resolve()
        refused = counter.produce(work, out / "release", compiler, observer,
                                  fixture=FIXTURE, mutations=nested.MUTATIONS)
        trace = counter.interpreter(work, out / "release", out / "rust.json", verify=verify)
    result = provenance(out)
    check(result["trace"] == trace and result["refused"] == refused, "changed release controls")
    (out / "release.json").write_bytes(flow.canonical(result))
    print(result)


def walk():
    """Require the live scalar proof and the general typed lemma before joining all statements."""
    required = ["Release." + n for n in (
        "live", "prepare", "resume", "leave", "turn", "rules", "parsed", "linked",
        "layout", "declared_count", "projected", "returns_value")]
    required.extend("Release.proof" + str(i) for i in range(17, 30) if i not in (23, 24))
    required.extend(("rearrange", "normalized", "inner_loop", "choice_ok", "sequence_ok",
                     "family", "checked", "typed", "valid", "substitution"))
    excluded = ["Release." + n for n in ("proof23", "proof24", "inventory", "unreachable_arm")]
    excluded.extend(("previous", "realizable", "witness"))
    setup = nested.control.STRUCTURED + "Nested."
    old = [setup + key for key in ("nested_valid", "Steps.substitution", "Contracts.nested_post")]
    old.append(flow.binding.claims.MATH + ".arithmetic")

    def vector(items):
        return ",".join("`" + n for n in items)

    return """import Lean
import LoanCanonicalRelease
open Lean
set_option maxHeartbeats 200000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let required := #[REQUIRED]
  let excluded := #[EXCLUDED]
  let mut seen : NameSet := {}
  let mut q := [ROOT]
  for _ in [:1000000] do
    let key :: tail := q | break
    q := tail
    if seen.contains key then continue
    let some decl := env.find? key | throwError "unknown declaration {key}"
    seen := seen.insert key
    for dep in decl.getUsedConstantsAsSet do
      unless seen.contains dep do q := dep :: q
  unless q.isEmpty do throwError "incomplete dependency scan"
  for n in required do
    unless seen.contains n do throwError "missing dependency {n}"
  for n in excluded do
    unless env.contains n do throwError "missing control {n}"
    if seen.contains n then throwError "unexpected dependency {n}"
  logInfo m!"Verified {required.size} required dependencies and {excluded.size} exclusions."
""".replace("ROOT", vector([NS + ".Release.runs"])).replace(
        "REQUIRED", vector([NS + "." + n for n in required])).replace(
        "EXCLUDED", vector([NS + "." + n for n in excluded] + old))


def projection(bundle, root, archive):
    release = provenance(archive)
    check((archive / "release.json").read_bytes() == flow.canonical(release), "changed release metadata")
    parent, earlier, _, _ = sparse.compose(bundle, root)
    prior = parent | earlier
    check(len(prior) == 526 and not prior.keys() & set(MODULES), "changed parents")
    generated = dict(LoanCanonicalClaims=claims(archive / "release", root / "nested"),
                     LoanCanonicalData=data(archive / "release"))
    new = {k: generated[k] if k in generated else (HERE / (k + ".lean")).read_text() for k in MODULES}
    check(machine.closure(prior | new, [MODULES[-1]]) == prior | new, "unreferenced proof")
    audit = machine.scalar.verified.theorem_audit(MODULES, [NS + "." + n for n in TARGETS], [MODULES[-1]])
    vm, scan = (HERE / VM).read_text(), walk()
    info = dict(prior=machine.digests(prior), modules=machine.digests(new), release=release,
                scripts=machine.digests(dict(audit=audit, vm=vm, dependencies=scan)))
    return prior, new, audit, scan, vm, info


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "dispatch", "inputs", "kamotsu", "observer"):
        p.add_argument("--" + key, type=Path)
    p.add_argument("--checked", action="append", type=Path, default=[],
                   help="reuse previously checked parent objects after checking each source")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    modes = p.add_mutually_exclusive_group(required=True)
    modes.add_argument("--archive", type=Path, help="compare the saved evidence without Lean")
    modes.add_argument("--work", type=Path, help="compile and execute in a new directory")
    modes.add_argument("--produce", type=Path, help="build a fresh release and record its Rust results")
    args = p.parse_args()
    if args.produce:
        check(args.kamotsu and args.observer, "missing frozen compiler or observer")
        produce(args.produce.resolve(), args.kamotsu.resolve(), args.observer.resolve())
        return
    check(args.bundle and args.dispatch, "specify the prior S1 and dispatch roots")
    check(not args.archive or not (args.checked or args.inputs), "offline mode reads only the archive")
    check(not args.work or not args.work.exists(), "choose a fresh proof directory")
    root = args.dispatch.resolve()
    archive = (args.archive or args.inputs or root / "canonical").resolve()
    prior, new, audit, scan, vm, info = projection(args.bundle.resolve(), root, archive)
    print(len(prior), "parents and", len(new), "canonical proof modules.", flush=True)
    rust = (archive / "rust.json").read_bytes()
    if args.archive:
        raw = (archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "unrecognized proof ledger")
        saved = json.loads(raw)
        lean = (archive / "executions.jsonl").read_bytes()
        check(saved["inputs"] == info and saved["comparison"] == loop.compare(rust, lean, verify)
              and saved["mutations"] == loop.controls(rust, lean, verify), "changed proof or comparison")
        print("Matched 29 statements, proof projections and 511 execution comparisons. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], prior)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, prior, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    checked = machine.execute(tree, ["--stdin"], audit)
    deps = machine.execute(tree, ["--stdin"], scan)
    check(len(checked) == len(deps) == 1 and checked[0].startswith("Audited ") and
          deps[0].startswith("Verified "), "missing proof audit")
    print(*checked, *deps, flush=True)
    (tree / VM).write_text(vm)
    observed = machine.execute(tree, ["--run", VM, str(archive / "release/core.json")])
    lean = ("\n".join(observed) + "\n").encode()
    comparison = loop.compare(rust, lean, verify)
    raw = flow.canonical(dict(inputs=info, logs=logs, assumptions=checked, dependencies=deps,
                              comparison=comparison, mutations=loop.controls(rust, lean, verify)))
    (tree / "executions.jsonl").write_bytes(lean)
    (tree / "report.json").write_bytes(raw)
    print(comparison, digest(raw))


if __name__ == "__main__":
    main()
