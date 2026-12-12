#!/usr/bin/env python3
"""Re-prove a released scalar Ukehi assertion from its canonical native receipt bytes."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from fixture_cli import rehearsal_flags

import core_witness as core
import dag_witness as dag
import mixed_statement
import receipt_identity


CORE_HEADER = """import Lean
import audit.NativeProof.RuntimeTrace
open NativeProof NativeProof.CoreExec NativeProof.Limbs
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open Lean in
def checkNativeProofAxioms (n : Name) : Elab.Command.CommandElabM Unit := do
  for a in ← collectAxioms n do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected assumption {a} in {n}"
"""
AFFINE = """fn compare(x: i32, y: i32) {
    assert 2 * (x as int) - 2 * (y as int) + 1 > 2 * ((x as int) - (y as int));
}
fn main() { compare(7, 7); }
"""
GUARDED = """fn compare(x: i32, y: i32) {
    if x >= y {
        assert 2 * (x as int) - 2 * (y as int) + 1 >= 0;
    }
}
fn main() { compare(7, 7); }
"""
PRODUCT = """fn verify_product(x: i32, y: i32, z: i32)
    requires (x as int) * (y as int) >= (z as int)
    requires x >= 0
{ assert (x as int) + 1 >= 1; }
fn main() {}
"""
FIXTURES = [
    ("affine", AFFINE, "main::compare#s0.assert.1", ["Int", "Int"], 2),
    ("guarded", GUARDED, "main::compare#s2.assert.1", ["Int", "Int", "Bool"], 4),
    ("product", PRODUCT, "main::verify_product#s0.assert.1", ["Int", "Int", "Int"], 5),
]


def digest(s):
    return dag.arr(map(str, bytes.fromhex(receipt_identity.file_key(s))))


def observed(trace, ofuda, data, goal_id):
    (obligation,) = ofuda["obligations"]
    goal = mixed_statement.render(trace["mixedSource"], trace["goal"], trace["statement"])
    mixed_statement.controls(trace["mixedSource"], trace["goal"], trace["statement"])
    prelude, defs, goals, base = receipt_identity.domain_inputs(
        trace["definitions"], [(goal_id, goal.statement)], ofuda["toolchain"])
    ((name, goal_digest),) = goals
    expected = {"profile": receipt_identity.PROFILE, "base": base, "id": name, "goal": goal_digest}
    if (prelude, defs, base) != (ofuda["toolchain"]["prelude"], ofuda["definitions"], ofuda["base"]):
        raise ValueError("regenerated prelude, definitions or replay base differs from the Ofuda")
    cert = json.loads(data)
    if set(cert) != {"id", "goal", "base", "profile", "translation", "weights"}:
        raise ValueError("the released fixture did not produce an ordinary direct certificate")
    if not (cert["translation"] == trace["selector"] == "direct" and trace["expected"] == expected
            and (trace["id"], trace["digest"]) == (name, goal_digest)
            and (obligation["id"], obligation["goal"], obligation["status"]) == (name, goal_digest, "proved")
            and all(cert[k] == v for k, v in expected.items())
            and obligation["evidence"] == receipt_identity.tagged("evidence", data)
            and cert["weights"] == trace["weights"]):
        raise ValueError("released Ofuda, evidence object and regenerated identity differ")
    matrices = [[[dag.integer(cell) for cell in r] for r in b] for b in trace["branches"]]
    for m, ws, call in zip(matrices, cert["weights"], trace["calls"], strict=True):
        observed_call, _ = core.matrix(m, ws)
        if observed_call != call:
            raise ValueError("the host arguments differ from the released rows and multipliers")
    return cert, matrices, expected, goal


def module(trace, cert, matrices, expected, goal, data, ids, kinds, hyp_count, product_premise=False):
    source = trace["mixedSource"]
    if [kind for _, kind in source["binders"]] != kinds or len(source["hyps"]) != hyp_count:
        raise ValueError("the regenerated declaration order or premise count changed")
    decls = dag.arr(f"({core.natural(i)},.{t.lower()})" for i, t in source["binders"])
    premises = dag.arr(h.lean for h in goal.premises)
    claim = source["claim"]
    if claim[:2] not in (["Infix", "Gt"], ["Infix", "Ge"]) or claim[2][:2] != ["Infix", "Add"] or claim[2][3] != ["Int", "1"]:
        raise ValueError("unexpected asserted affine inequality")
    changed = [*claim[:2], [*claim[2][:3], ["Int", "-1"]], claim[3]]
    width = len(matrices[0][0])-1
    rows = dag.arr(dag.arr("Prefix.rowOf "+dag.arr(map(str, r)) for r in m) for m in matrices)
    identity = (f'⟨{json.dumps(expected["profile"])},{digest(expected["base"])},'
                f'{json.dumps(expected["id"])},{digest(expected["goal"])}⟩')
    program = f'⟨actual,{ids["contradiction"]},{ids["add_at"]},{ids["add_product"]},{ids["greater"]},rfl,rfl,rfl,rfl⟩'
    typed_cases = "\n".join(f"      | {p} => cases atPos; rfl" for p in range(len(kinds)))
    tested_valuation = "if p = 2 then .boolean true else .num 0" if "Bool" in kinds else ".num 0"
    prepare = "MixedProductPremises.prepare" if product_premise else "MixedGoal.prepareSource"
    checker = "MixedProductPremises.checked_bytes" if product_premise else "MixedReceipt.checked_bytes"
    imports = "MixedProductSource" if product_premise else "MixedReceipt"
    source_proof = f"""import audit.NativeProof.{imports}
open NativeProof
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
namespace ObservedSource
def ds : List MixedDeclarations.Decl := {decls}
def ps : List RawGround.Raw := {premises}
def claim : RawGround.Raw := {goal.claim.lean}
def changed : RawGround.Raw := {mixed_statement.term(changed, goal.names).lean}
def hints : Scheduler.Hints := ⟨fun _ => false,fun _ _ => false,fun _ => false⟩
def rows : Branches := {rows}
def prepared (g : RawGround.Raw) := {prepare} ds g ps 32 .disabled hints 256
theorem regenerated : prepared claim = some ({width},rows) := by cbv
end ObservedSource
"""
    receipt_proof = f"""import Source
import Matched
import audit.NativeProof.EvidenceRoundtrip
open NativeProof NativeProof.EvidenceReplay ObservedSource
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
private def k : DirectAffineGoal.Kernel := {program}
private def identity : Expected := {identity}
private def cert : Cert := ⟨identity,.direct,[],[],[],{dag.arr(dag.arr(map(str,ws)) for ws in cert["weights"])},false⟩
private def bytes : Bytes := {dag.arr(map(str, data))}
private theorem decoded : EvidenceRead.read bytes = some cert :=
  EvidenceRoundtrip.read_canonical cert bytes rfl rfl (by decide +kernel)
private def replay (g : RawGround.Raw) (b : Bytes) :=
  MixedReceipt.replayPrepared (prepared g) k 2048 EvidenceRead.read identity b
theorem replayed : replay claim bytes = some () := by
  unfold replay MixedReceipt.replayPrepared
  rw [EvidenceRead.replay_eq _ _ _ _ _ _ decoded,regenerated]
  decide +kernel
theorem released_claim (rho : Nat → BinderRead.Source α) (typed : MixedDeclarations.Typed ds rho)
    (holds : ∀ p ∈ ps, DirectFormula.original 32 p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    DirectFormula.original 32 claim (MixedGoal.sourceEnv ds rho) = some (.p true) :=
  {checker} ds claim ps 32 hints 256 k 2048 EvidenceRead.read identity bytes replayed rho typed holds
theorem changed_bytes : replay claim (bytes ++ [32]) = none := by
  exact EvidenceRoundtrip.trailing_rejected _ _ _ _ _ _ _ (by decide)
private def model ({"p" if "Bool" in kinds else "_"} : Nat) : BinderRead.Source Unit := {tested_valuation}
theorem changed_source : replay changed bytes = none := by
  cases h : replay changed bytes with
  | none => rfl
  | some result =>
    cases result
    have typed : MixedDeclarations.Typed ds model := by
      intro p id t atPos _
      match p with
{typed_cases}
      | n+{len(kinds)} => simp [ds] at atPos
    have impossible := {checker} ds changed ps 32 hints 256 k 2048 EvidenceRead.read identity bytes h model typed (by
      intro p hp
      simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with {" | ".join("rfl" for _ in source["hyps"])} <;> decide +kernel)
    have falseClaim : DirectFormula.original 32 changed (MixedGoal.sourceEnv ds model) = some (.p false) := by decide +kernel
    rw [falseClaim] at impossible
    contradiction
run_cmd checkNativeProofAxioms `released_claim
run_cmd checkNativeProofAxioms `ObservedSource.regenerated
run_cmd checkNativeProofAxioms `replayed
run_cmd checkNativeProofAxioms `changed_bytes
run_cmd checkNativeProofAxioms `changed_source
"""
    return source_proof, receipt_proof


def run(args, cwd, env=None):
    subprocess.run(args, cwd=cwd, env=env, check=True)


def qualify(kamotsu, harness, lean_bin, lean_path, work, source_text, goal_id, kinds, hyp_count,
            *, product_premise):
    # Use one immutable executable to produce and independently replay this Ofuda.
    system_path = [path for path in os.get_exec_path() if os.path.isabs(path) and
                   not any(shutil.which(tool, path=path) for tool in ("lean", "lake", "elan"))]
    native = dict(os.environ, PATH=os.pathsep.join(system_path), ELAN_HOME=str(work / "absent-elan"),
                  KAMOTSU_EVIDENCE_CACHE="off")
    run([kamotsu, "new", "mixedcheck"], work, native)
    pkg = work / "mixedcheck"
    (pkg / "src/main.mkt").write_text(source_text)
    run([kamotsu, "--package", pkg, "check"], work, native)
    if source_text.count("+ 1") != 1:
        raise ValueError("expected exactly one asserted constant to change")
    bad = work / "changed"
    shutil.copytree(pkg, bad, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    (bad / "src/main.mkt").write_text(source_text.replace("+ 1", "- 1"))
    refused = subprocess.run([kamotsu, "--package", bad, "check"], cwd=work, env=native,
                             capture_output=True, text=True)
    if refused.returncode != 1 or f"open obligation `{goal_id}`" not in refused.stderr:
        raise ValueError(f"the changed assertion must fail ordinary compilation: {refused.stderr}")
    run([kamotsu, "--package", pkg, "build", "--release", *rehearsal_flags(kamotsu), "--native-proofs"], work, native)
    release = pkg / "target/release"
    archive = release / "mixedcheck.ofuda"
    run([kamotsu, "--package", pkg, "verify", *rehearsal_flags(kamotsu), archive, release / "mixedcheck"], work, native)
    ofuda = json.loads(archive.read_bytes())
    (obligation,) = ofuda["obligations"]
    digest(obligation["evidence"])
    evidence = release / "mixedcheck.evidence" / obligation["evidence"][7:]
    output = work / "trace.json"
    env = dict(native, MAKOTO_AUDIT_PACKAGE=str(pkg), MAKOTO_AUDIT_GOAL=goal_id,
               MAKOTO_AUDIT_EVIDENCE=str(evidence), MAKOTO_AUDIT_TRACE=str(output))
    run([harness, "--ignored", "--exact", dag.TEST], work, env)
    trace = json.loads(output.read_bytes())
    data = evidence.read_bytes()
    cert, matrices, expected, goal = observed(trace, ofuda, data, goal_id)
    canonical = json.dumps(trace["kernel"], ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    core.check_core_pin(canonical)
    declaration, ids = core.declaration(trace["kernel"]["fns"])
    (work / "Matched.lean").write_text(CORE_HEADER + declaration)
    source_proof, receipt_proof = module(trace, cert, matrices, expected, goal, data, ids, kinds, hyp_count,
                                        product_premise=product_premise)
    (work / "Source.lean").write_text(source_proof)
    (work / "Receipt.lean").write_text(receipt_proof)
    penv = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work),str(lean_path),str(core.FORMAL / ".lake/build/lib/lean")]))
    for name in ("Source", "Matched", "Receipt"):
        run([lean_bin / "lean", "-DwarningAsError=true", "-o", name+".olean", name+".lean"], work, penv)
        run([lean_bin / "leanchecker", name], work, penv)
    print(f"Verified {goal_id} from {len(data)} canonical bytes with original binder IDs "
          f"{[i for i, _ in trace['mixedSource']['binders']]}, and the observed checker. "
          "Raw Ukehi terms matched the canonical statement, goal digest and replay base. "
          "Changed declarations, operands, statement and evidence bytes refused.")


def release_compiler():
    return dag.cargo_executable(["build", "--release", "--locked", "--offline", "-p", "kamotsu",
                                 "--bin", "kamotsu"], "bin")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--kamotsu", type=Path, help="native release compiler (default: current Cargo build)")
    p.add_argument("--harness", type=Path, help="matching kamotsu lib test executable (default: current Cargo build)")
    p.add_argument("--lean-bin", type=Path, help="lean and leanchecker directory (default: project Lake toolchain)")
    p.add_argument("--lean-path", type=Path, default=core.FORMAL / ".lake/build/lib/lean",
                   help="compiled audit module root (default: local formal build)")
    args = p.parse_args()
    kamotsu = (args.kamotsu or release_compiler()).resolve(strict=True)
    harness = (args.harness or dag.lib_test_harness()).resolve(strict=True)
    lean_bin = args.lean_bin or Path(subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=core.FORMAL, text=True).strip()).parent
    lean_path = args.lean_path.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-released-receipt-") as tmp:
        # Cargo may replace a target executable while another audit is running.
        pinned_cli = shutil.copy2(kamotsu, Path(tmp) / "kamotsu")
        pinned_harness = shutil.copy2(harness, Path(tmp) / "observer")
        for name, source_text, goal_id, kinds, hyp_count in FIXTURES:
            where = Path(tmp).resolve() / name
            where.mkdir()
            qualify(pinned_cli, pinned_harness, lean_bin.resolve(strict=True), lean_path, where,
                    source_text, goal_id, kinds, hyp_count, product_premise=name == "product")


if __name__ == "__main__":
    main()
