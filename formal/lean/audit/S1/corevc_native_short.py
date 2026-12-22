"""Rebuild scalar Core tables and prove actual checker executions on small words."""
import argparse
import json
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import corevc_native as base


# Inspect the compiled modules from a separate Lean process, as in NativeAxioms.lean.
# Include private helpers and controls that do not feed the final receipt theorem.
SHORT_AUDIT = """import Lean
import CoreVCNativeShortControls
open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked : Array Name := #[]
  for mod in #[`CoreVCNativeShort, `CoreVCNativeShortWire, `CoreVCNativeShortControls] do
    let some i := env.getModuleIdx? mod | throwError "missing module {mod}"
    let some data := env.header.moduleData[i]? | throwError "missing declarations for {mod}"
    let before := checked.size
    for decl in data.constants do
      match decl with
      | .axiomInfo a => throwError "unexpected assumption {a.name} in {mod}"
      | .thmInfo t =>
        for dep in ← collectAxioms t.name do
          unless allowed.contains dep do
            throwError "{t.name} depends on disallowed dependency {dep}"
        checked := checked.push t.name
      | _ => pure ()
    if checked.size == before then throwError "no theorems in {mod}"
  for control in #[`NativeProof.ShortReplay.Controls.arithmetic,
      `NativeProof.ShortReplay.Controls.limits, `NativeProof.ShortReplay.Controls.actual] do
    unless checked.contains control do throwError "missing control {control}"
  logInfo m!"Audited assumptions of {checked.size} short replay theorems."
"""


def accelerate(source):
    prev = '''theorem decoded : EvidenceRead.read receipt.bytes = some (direct e ws) :=
  EvidenceRoundtrip.read_canonical _ _ rfl rfl (by decide +kernel)'''
    new = '''theorem bytes_exact : EvidenceWire.canonical (direct e ws) = some receipt.bytes :=
  ShortWire.canonical (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem decoded : EvidenceRead.read receipt.bytes = some (direct e ws) :=
  EvidenceRoundtrip.read_canonical _ _ rfl rfl bytes_exact'''
    old = '''  rw [replay_rows routed regenerated]
  unfold MixedReceipt.replayPrepared accept
  rw [routed]
  decide +kernel'''
    checked = '''  rw [replay_rows routed regenerated]
  exact ShortWire.replay routed bytes_exact (by decide +kernel) (by decide +kernel)'''
    mismatch = '''  unfold MixedReceipt.replayPrepared accept
  rw [routed]
  decide +kernel'''
    if source.count(prev) != 1 or source.count(old) != 1:
        raise ValueError("review updated replay argument")
    source = source.replace(prev, new).replace(old, checked)
    if source.count(mismatch) != 1:
        raise ValueError("review changed identifier control")
    return source.replace(mismatch, "  exact ShortWire.reject routed (by decide +kernel)")


def indexed(proof, budget, width, count):
    """Give each expensive matrix reduction its own kernel declaration."""
    old = "  exact ShortWire.replay routed bytes_exact (by decide +kernel) (by decide +kernel)"
    if proof.count(old) != 1:
        raise ValueError("changed branch verification goal")
    checks = "".join(
        f"private theorem rowSet{k} : ShortWire.atIndex {budget} (some ({width},rows)) ws {k} = true"
        " := by decide +kernel\n" for k in range(count))
    choices = " ∨ ".join(f"i = {k}" for k in range(count))
    cases = "|".join("rfl" for _ in range(count))
    steps = "\n".join(f"  · exact rowSet{k}" for k in range(count))
    new = f"""  apply ShortWire.replay routed bytes_exact (by decide +kernel)
  apply ShortWire.byIndex (n := {count}) (by decide +kernel) (by decide) (by decide)
  intro i lt
  have idx : {choices} := by omega
  rcases idx with {cases}
{steps}"""
    return checks + proof.replace(old, new)


def split(work, i):
    """Only change proofs of observations. Keep all data and the target theorem."""
    path = work / f"CoreVCNativeGoal{i}.lean"
    original = path.read_text()
    source = accelerate(original)
    namespace = f"{base.NS}.Example.Goal{i}"
    if source.count("theorem bytes_exact") != 1 or source.count(f"namespace {namespace}\n") != 1:
        raise ValueError("changed generated module")
    inputs, proof = source.split("theorem bytes_exact")
    # Separating graph regeneration from wire reduction limits peak memory.
    (work / f"CoreVCNativeInputs{i}.lean").write_text(inputs + f"end {namespace}\n")
    header = f"""import CoreVCNativeInputs{i}
import CoreVCNativeShortWire
namespace {namespace}
open Bridge NativeProof EvidenceReplay
set_option maxRecDepth 131072
set_option maxHeartbeats 60000000
"""
    proof = "theorem bytes_exact" + proof
    trace = json.loads((work / f"trace{i}.json").read_bytes())
    fuel, budget = base.limits(trace)
    if fuel > 256:
        rows = trace["branches"]
        proof = indexed(proof, budget, len(rows[0][0]) - 1, len(rows))
        header = header.replace("import CoreVCNativeShortWire", "import CoreVCNativeBatch")
    path.write_text(header + proof)


def check(work, prior, megabytes):
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
    lean = ["lean", "-j1", "-s", "131072", f"-M{megabytes}", "-DwarningAsError=true"]
    built = reused = 0
    for name, source in base.modules(work, ["CoreVCNativeShortControls", "CoreVCNativeExample"]):
        obj = source.removesuffix(".lean") + ".olean"
        # A trusted cache may predate an additional prerequisite. Compile missing
        # pairs locally, but refuse incomplete pairs or a mismatched source.
        if (prior and not name.startswith("CoreVCNative")
                and ((prior / source).exists() or (prior / obj).exists())):
            if (not (prior / source).is_file() or not (prior / obj).is_file()
                    or (prior / source).read_bytes() != (work / source).read_bytes()):
                raise ValueError("missing or changed prerequisite " + name)
            shutil.copyfile(prior / obj, work / obj)
            reused += 1
            continue
        print("Checking " + name, flush=True)
        subprocess.run([*lean, "-o", obj, source], cwd=work, env=env, check=True)
        subprocess.run(["leanchecker", name], cwd=work, env=env, check=True)
        if name == "CoreVCNativeShortControls":
            subprocess.run([*lean, "--stdin"], input=SHORT_AUDIT, text=True, cwd=work, env=env, check=True)
        built += 1
    print(f"Kernel-rechecked {built} modules, reused {reused} prerequisite modules.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", choices=("distance", "loop", "rec"), default="distance")
    parser.add_argument("--kamotsu", required=True, type=Path)
    parser.add_argument("--harness", required=True, type=Path)
    parser.add_argument("--output", type=Path, help="new directory for release and proof evidence")
    parser.add_argument("--reuse-imports", type=Path, help="prechecked imports with adjacent matching sources")
    parser.add_argument("--lean-mb", type=int, default=6500, help="per Lean compiler memory limit in MB")
    args = parser.parse_args()
    if args.lean_mb <= 0:
        raise ValueError("expected a positive Lean memory budget")
    version = (base.core_vc.check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    with tempfile.TemporaryDirectory(prefix="short-native-") as tmp:
        frozen = []
        for source, name in ((args.kamotsu, "kamotsu"), (args.harness, "test-harness")):
            p = Path(tmp).resolve() / name
            shutil.copyfile(source.resolve(strict=True), p)
            p.chmod(0o555)
            digest = sha256(p.read_bytes()).hexdigest()
            print(f"Frozen {name} sha256 {digest}", flush=True)
            frozen.append((p, digest))
        work = (args.output or Path(tmp) / "run").resolve()
        work.mkdir()
        if args.program == "distance":
            count = base.generate(work, frozen[0][0], frozen[1][0], True)
            result = "Calls.Checked"
        else:
            import corevc_native_flow as flow
            count = flow.generate(work, frozen[0][0], frozen[1][0], args.program)
            result = flow.TABLES[args.program][1] + ".all_inputs"
        if any(sha256(p.read_bytes()).hexdigest() != prior for p, prior in frozen):
            raise ValueError("compiler or observer changed")
        for i in range(count):
            split(work, i)
        check(work, args.reuse_imports.resolve(strict=True) if args.reuse_imports else None, args.lean_mb)
        print(f"Derived {result} from the Core bytes and {count} direct native receipts.", flush=True)


if __name__ == "__main__":
    main()
