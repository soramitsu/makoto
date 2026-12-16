"""Prove a released bounds-selector assertion from Ukehi syntax and its own evidence bytes."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from fixture_cli import rehearsal_flags

import mixed_receipt as mixed
import mixed_statement
import receipt_identity as identity

GOAL = "main::residue#s0.assert.1"
SOURCE = """fn residue(x: i32) {
    assert (x as int) % 7 < 7;
}
fn main() { residue(-1); }
"""


def theorem(source, lifted, data, cert, expected, ids):
    arr = mixed.dag.arr
    decls = arr(f"({mixed.core.natural(i)},.{kind.lower()})" for i, kind in source["binders"])
    premises = arr(p.lean for p in lifted.premises)
    _, _, remainder, upper = source["claim"]
    if upper != ["Int", "7"] or remainder[:2] != ["Infix", "Mod"]:
        raise ValueError("unexpected remainder assertion")
    changed = mixed_statement.term(["Infix", "Lt", remainder, ["Int", "6"]], lifted.names)
    kernel = (f'⟨actual,{ids["contradiction"]},{ids["add_at"]},{ids["add_product"]},'
              f'{ids["greater"]},rfl,rfl,rfl,rfl⟩')
    return f"""import Matched
import audit.NativeProof.BoundsReceipt
import audit.NativeProof.EvidenceRead
open NativeProof NativeProof.EvidenceReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
def ds : List MixedDeclarations.Decl := {decls}
def ps : List RawGround.Raw := {premises}
def claim : RawGround.Raw := {lifted.claim.lean}
def changed : RawGround.Raw := {changed.lean}
private def kernel : DirectAffineGoal.Kernel := {kernel}
private def expected : Expected := ⟨EvidenceSource.profile,{mixed.digest(expected["base"])},
  {json.dumps(expected["id"])},{mixed.digest(expected["goal"])}⟩
private def bytes : Bytes := {arr(map(str, data))}
private def cert : Cert := ⟨expected,.bounds,[],[],[],{arr(arr(map(str,ws)) for ws in cert["weights"])},false⟩
deriving instance DecidableEq for Cert
private theorem decoded : EvidenceRead.read bytes = some cert := by decide +kernel
private def replay (t : RawGround.Raw) (bs : Bytes) := BoundsReceipt.replay ds ps.length t 16 kernel 2048
  EvidenceRead.read expected bs
private theorem established : RawBounds.establish ds ps.length 16 claim = true := by cbv
private theorem refused : RawBounds.establish ds ps.length 16 changed = false := by cbv
theorem accepted_bytes : replay claim bytes = some () := by
  unfold replay BoundsReceipt.replay
  rw [EvidenceRead.replay_eq _ _ _ _ _ _ decoded, established]
  decide +kernel
theorem original_claim (rho : Nat → BinderRead.Source α) (typed : MixedDeclarations.Typed ds rho) :
    DirectFormula.original 17 claim (MixedGoal.sourceEnv ds rho) = some (.p true) :=
  BoundsReceipt.checked_bytes _ _ _ _ _ _ _ _ _ accepted_bytes rho typed
theorem changed_claim : replay changed bytes = none := by
  unfold replay BoundsReceipt.replay
  rw [EvidenceRead.replay_eq _ _ _ _ _ _ decoded, refused]
  decide +kernel
theorem changed_bytes : replay claim (bytes ++ [10]) = none := by
  unfold replay BoundsReceipt.replay
  rw [established]
  decide +kernel
-- The rejected strict upper bound is false at x = -1 in Euclidean arithmetic.
theorem counterexample : DirectFormula.original 17 changed (MixedGoal.sourceEnv ds
    (fun _ => (BinderRead.Source.num (-1) : BinderRead.Source Unit))) = some (.p false) ∧
    ∀ p ∈ ps, DirectFormula.original 17 p (MixedGoal.sourceEnv ds
    (fun _ => (BinderRead.Source.num (-1) : BinderRead.Source Unit))) = some (.p true) := by
  refine ⟨by decide +kernel,?_⟩
  intro p hp
  simp only [ps,List.mem_singleton] at hp
  subst p
  decide +kernel
run_cmd checkNativeProofAxioms `decoded
run_cmd checkNativeProofAxioms `accepted_bytes
run_cmd checkNativeProofAxioms `original_claim
run_cmd checkNativeProofAxioms `changed_claim
run_cmd checkNativeProofAxioms `changed_bytes
run_cmd checkNativeProofAxioms `counterexample
"""


def qualify(work, cli, harness, lean_path):
    path = [p for p in os.get_exec_path() if os.path.isabs(p) and
            not any(shutil.which(t, path=p) for t in ("lean", "lake", "elan"))]
    native = dict(os.environ, PATH=os.pathsep.join(path), ELAN_HOME=str(work / "absent-elan"),
                  KAMOTSU_EVIDENCE_CACHE="off")
    subprocess.run([cli, "new", "residue"], cwd=work, env=native, check=True)
    pkg = work / "residue"
    (pkg / "src/main.mkt").write_text(SOURCE)
    cmd = [cli, "--package", pkg]
    subprocess.run([*cmd, "build", "--release", *rehearsal_flags(cli)], cwd=work, env=native, check=True)
    release = pkg / "target/release"
    archive = release / "residue.ofuda"
    subprocess.run([*cmd, "verify", *rehearsal_flags(cli), archive, release / "residue"], cwd=work, env=native, check=True)
    env = dict(native, MAKOTO_AUDIT_PACKAGE=str(pkg), MAKOTO_AUDIT_TRACE=str(work / "inventory.json"))
    subprocess.run([harness, "--exact", identity.OBSERVER, "--ignored"], env=env, check=True)
    inventory = json.loads((work / "inventory.json").read_bytes())
    ofuda = json.loads(archive.read_bytes())
    bundle = archive.with_suffix(".evidence")
    count = identity.check(ofuda, inventory, lambda key: (bundle / key).read_bytes())
    if count != 2:
        raise ValueError("expected both the assertion and the divisor’s well-definedness obligation")
    obligation, = (o for o in ofuda["obligations"] if o["id"] == GOAL)
    artifact = bundle / identity.file_key(obligation["evidence"])
    env.update(MAKOTO_AUDIT_GOAL=GOAL, MAKOTO_AUDIT_EVIDENCE=str(artifact), MAKOTO_AUDIT_TRACE=str(work / "trace.json"))
    subprocess.run([harness, "--exact", mixed.dag.TEST, "--ignored"], env=env, check=True)
    trace = json.loads((work / "trace.json").read_bytes())
    data = artifact.read_bytes()
    cert = json.loads(data)
    if (trace["selector"] != "bounds" or cert["translation"] != "bounds" or
            trace["branches"] != [[["-1"]]] or trace["weights"] != cert["weights"]):
        raise ValueError("the released bounds selector did not produce its constant matrix")
    source = trace["mixedSource"]
    lifted = mixed_statement.render(source, trace["goal"], trace["statement"])
    statements = [(i, lifted.statement if i == GOAL else s) for i,s in inventory["statements"]]
    if statements != [tuple(item) for item in inventory["statements"]]:
        raise ValueError("the raw source lift disagrees with the ordered goal inventory")
    _, _, goals, base = identity.domain_inputs(trace["definitions"], statements, ofuda["toolchain"])
    expected = {"profile": identity.PROFILE, "base": base, "id": GOAL, "goal": dict(goals)[GOAL]}
    if trace["expected"] != expected or any(cert[k] != v for k,v in expected.items()):
        raise ValueError("regenerated bounds goal identity differs from the receipt")
    mixed.core.check_core_pin(identity.canonical(trace["kernel"]))
    bodies, ids = mixed.core.declaration(trace["kernel"]["fns"])
    (work / "Matched.lean").write_text(mixed.CORE_HEADER + bodies)
    (work / "Bounds.lean").write_text(theorem(source, lifted, data, cert, expected, ids))
    lean = Path(subprocess.check_output(["lake", "env", "which", "lean"], cwd=mixed.core.FORMAL, text=True).strip()).parent
    formal = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(lean_path), str(mixed.core.FORMAL / ".lake/build/lib/lean")]))
    for module in ("Matched", "Bounds"):
        subprocess.run([lean / "lean", "-DwarningAsError=true", "-o", module+".olean", module+".lean"],
                       cwd=work, env=formal, check=True)
        subprocess.run([lean / "leanchecker", module], cwd=work, env=formal, check=True)
    (pkg / "src/main.mkt").write_text(SOURCE.replace("< 7", "< 6"))
    bad = subprocess.run([*cmd, "build", "--release", *rehearsal_flags(cli)], cwd=work, env=native, capture_output=True, text=True)
    if bad.returncode == 0 or GOAL not in bad.stderr + bad.stdout:
        raise ValueError("the false remainder bound did not reopen the original assertion")
    print(f"Replayed {GOAL} from {len(data)} canonical bytes and checked its false edit at x = -1.")


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path)
    parser.add_argument("--harness", type=Path)
    parser.add_argument("--lean-path", type=Path, default=mixed.core.FORMAL / ".lake/build/lib/lean")
    args = parser.parse_args()
    cli = (args.kamotsu or mixed.release_compiler()).resolve(strict=True)
    harness = (args.harness or mixed.dag.lib_test_harness()).resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-bounds-receipt-") as tmp:
        work = Path(tmp).resolve()
        qualify(work, shutil.copy2(cli, work/"kamotsu"), shutil.copy2(harness, work/"observer"), args.lean_path.resolve())


if __name__ == "__main__":
    main()
