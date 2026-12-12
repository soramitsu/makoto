"""Replay the four output_byte bounds certificates of a verified signed Norito release."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import mixed_receipt as mixed
import mixed_statement
import receipt_identity as identity


def terms(index, width, rule):
    """The two neighboring shift obligations of SHA-256 and SHA-512."""
    def num(n):
        return ["Int", str(n)]
    def op(k, a, b):
        return ["Infix", k, a, b]
    shift = op("Mul", op("Sub", num(width // 8 - 1), op("Mod", ["Var", index], num(width // 8))), num(8))
    if rule == 5:
        return op("Lt", shift, num(width)), op("Lt", shift, num(width - 8)), 0
    within = op("Le", shift, num(2**32 - 1))
    return op("And", op("Le", num(0), shift), within), op("And", op("Lt", num(0), shift), within), width // 8 - 1


def observe(package, archive, ofuda, harness, goal_id, work):
    trace = work / "inventory.json"
    obs = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(package), MAKOTO_AUDIT_GOAL=goal_id, MAKOTO_AUDIT_TRACE=str(trace))
    subprocess.run([harness, "--exact", identity.OBSERVER, "--ignored"], check=True, env=obs, stdout=subprocess.DEVNULL)
    return validate(archive, ofuda, goal_id, json.loads(trace.read_bytes()))


def validate(archive, ofuda, goal_id, inventory):
    objects = archive.with_suffix(".evidence")
    def load(key):
        return (objects / key).read_bytes()

    identity.check(ofuda, inventory, load)
    src = inventory["selected"]
    if src["statement"] != dict(inventory["statements"])[goal_id]:
        raise ValueError(f"selected statement differs from the ordered inventory for {goal_id}")
    _, _, goals, base = identity.domain_inputs(inventory["definitions"], inventory["statements"], ofuda["toolchain"])
    ob, = [o for o in ofuda["obligations"] if o["id"] == goal_id]
    data = load(identity.file_key(ob["evidence"]))
    cert = json.loads(data)
    if cert["translation"] != "bounds" or cert["weights"] != [[1]]:
        raise ValueError(f"{goal_id} no longer uses the expected bounds witness")
    return src, base, dict(goals)[goal_id], data


def qualify_goal(package, archive, ofuda, harness, goal_id, width, rule, ids, work):
    inputs = observe(package, archive, ofuda, harness, goal_id, work)
    return render(goal_id, width, rule, ids, work, *inputs)


def render(goal_id, width, rule, ids, work, src, base, goal_digest, data):
    binders = src["binders"]
    if ([k for _, k in binders] != ["List Int", "Int"] or src["names"] != ["x0_words", "x0_i"]
            or src["names"] != src["spellings"] or binders[0][0] == binders[1][0] or src["premises"] != 2):
        raise ValueError(f"declarations or assumptions changed for {goal_id}")
    names = dict(zip([i for i, _ in binders], src["names"], strict=True))
    claim, edited, witness = terms(binders[1][0], width, rule)
    actual = mixed_statement.term(src["claim"], names)
    changed = mixed_statement.term(edited, names)
    statement = src["statement"]
    header, first, second, last = statement.splitlines()
    if (src["claim"] != claim or header != "∀ (x0_words : List Int) (x0_i : Int),"
            or last != "  " + actual.text):
        raise ValueError(f"raw term and canonical statement differ for {goal_id}")
    maxword = 2**width - 1
    # Pin the complete hypothesis syntax before proving the exact printed proposition.
    if (first != f"  (h1 : ((Makoto.Seq.len x0_words) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_words w0)) ∧ ((Makoto.Seq.get x0_words w0) ≤ ({maxword} : Int)))))) →"
            or second != f"  (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i < ({width} : Int))) →"):
        raise ValueError(f"unexpected hypotheses for {goal_id}")
    arr = mixed.dag.arr

    mutated = "\n".join([header, first, second, "  " + changed.text])
    if rule == 4:
        lo = mixed_statement.term(claim[2],names)
        hi = mixed_statement.term(claim[3],names)
        expr = mixed_statement.term(claim[2][3],names)
        bridge = f"""  let env := MixedGoal.sourceEnv ds (assignment x0_words x0_i)
  have lower : DirectFormula.original 16 {lo.lean} env = some (.p (decide ({lo.text}))) := by
    change RawGround.combine (RawGround.evaluator RawGround.sourceInstruction) .le (.z 0) (.z ({expr.text})) = _
    rw [RawGround.integer_source]
    rfl
  have upper : DirectFormula.original 16 {hi.lean} env = some (.p (decide ({hi.text}))) := by
    change RawGround.combine (RawGround.evaluator RawGround.sourceInstruction) .le (.z ({expr.text})) (.z 4294967295) = _
    rw [RawGround.integer_source]
    rfl
  change (DirectFormula.original 16 {lo.lean} env).bind (fun x =>
    match RawGround.early .and x with
    | some v => some v
    | none => (DirectFormula.original 16 {hi.lean} env).bind
      (RawGround.combine (RawGround.evaluator RawGround.sourceInstruction) .and x)) = _ at result
  rw [lower,upper] at result
  change (match RawGround.early .and (.p (decide ({lo.text}))) with
    | some v => some v
    | none => RawGround.combine (RawGround.evaluator RawGround.sourceInstruction) .and
        (.p (decide ({lo.text}))) (.p (decide ({hi.text})))) = _ at result
  have combined := (RawGround.proposition_source .and ({lo.text}) ({hi.text})).symm.trans result
  simpa only [RawGround.propSource,Option.some.injEq,RawGround.V.p.injEq,decide_eq_true_eq] using combined"""
    else:
        bridge = f"""  change some (RawGround.V.p (decide ({actual.text}))) = some (.p true) at result
  simpa only [Option.some.injEq,RawGround.V.p.injEq,decide_eq_true_eq] using result"""
    lean = f"""import Matched
import audit.NativeProof.BoundsReceipt
import audit.NativeProof.EvidenceRoundtrip
open NativeProof NativeProof.EvidenceReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
private def ds : List MixedDeclarations.Decl := [({mixed.core.natural(binders[0][0])},.list 0),({mixed.core.natural(binders[1][0])},.int)]
private def claim : RawGround.Raw := {actual.lean}
private def changed : RawGround.Raw := {changed.lean}
private def k : DirectAffineGoal.Kernel := {kernel_term(ids)}
private def expected : Expected := ⟨EvidenceSource.profile,{mixed.digest(base)},{json.dumps(goal_id)},{mixed.digest(goal_digest)}⟩
private def bytes : Bytes := {arr(map(str,data))}
private def cert : Cert := ⟨expected,.bounds,[],[],[],[[1]],false⟩
private def replay (t : RawGround.Raw) (b : Bytes) := BoundsReceipt.replay ds 2 t 16 k 2048 EvidenceRead.read expected b
private theorem decoded : EvidenceRead.read bytes = some cert :=
  EvidenceRoundtrip.read_canonical cert bytes (by decide) (by decide) (by decide +kernel)
theorem replayed : replay claim bytes = some () := by
  unfold replay BoundsReceipt.replay
  rw [EvidenceRead.replay_eq cert _ _ _ _ _ decoded]
  decide +kernel
theorem source_claim (rho : Nat → BinderRead.Source α) (typed : MixedDeclarations.Typed ds rho) :
    DirectFormula.original 17 claim (MixedGoal.sourceEnv ds rho) = some (.p true) :=
  BoundsReceipt.checked_bytes _ _ _ _ _ _ _ _ _ replayed rho typed
private def assignment (words : List Int) (i : Int) : Nat → BinderRead.Source Int
  | 0 => .seq 0 words | _ => .num i
private theorem typed (words : List Int) (i : Int) : MixedDeclarations.Typed ds (assignment words i) := by
  intro p id t atPos _
  match p with
  | 0 => cases atPos; rfl
  | 1 => cases atPos; rfl
  | n+2 => simp [ds] at atPos
theorem printed_claim : {statement} := by
  intro x0_words x0_i _ _
  have result := source_claim (assignment x0_words x0_i) (typed x0_words x0_i)
{bridge}
theorem edited_claim : replay changed bytes = none := by decide +kernel
theorem altered_bytes : replay claim (bytes ++ [32]) = none := by decide +kernel
private theorem zero_get (i : Int) : Makoto.Seq.get (List.replicate 8 (0 : Int)) i = 0 := by
  unfold Makoto.Seq.get
  split
  · simp only [List.getD,List.getElem?_replicate]
    split <;> rfl
  · rfl
theorem false_edit : ¬ ({mutated}) := by
  intro accepted
  have impossible := accepted (List.replicate 8 0) {witness} (by
    constructor
    · decide
    · intro i _ _
      rw [zero_get]; decide) (by decide)
  revert impossible
  decide
run_cmd checkNativeProofAxioms `replayed
run_cmd checkNativeProofAxioms `printed_claim
run_cmd checkNativeProofAxioms `edited_claim
run_cmd checkNativeProofAxioms `altered_bytes
run_cmd checkNativeProofAxioms `false_edit
"""
    module = f"Shift{width}_{rule}"
    (work / (module + ".lean")).write_text(lean)
    return module


def kernel_term(ids):
    return (f'⟨actual,{ids["contradiction"]},{ids["add_at"]},{ids["add_product"]},'
              f'{ids["greater"]},rfl,rfl,rfl,rfl⟩')


def compile_module(lean, env, work, name):
    subprocess.run([lean / "lean", "-DwarningAsError=true", "-o", name+".olean", name+".lean"],
                   cwd=work, env=env, check=True)
    subprocess.run([lean / "leanchecker", name], cwd=work, env=env, check=True)


def prepare(work, lean_path, runner=None):
    kernel = json.loads(mixed.core.core_bytes(mixed.core.runner(runner)))
    bodies, ids = mixed.core.declaration(kernel["fns"])
    lean = Path(subprocess.check_output(["lake","env","which","lean"], cwd=mixed.core.FORMAL, text=True).strip()).parent
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(lean_path.resolve()), str(mixed.core.FORMAL / ".lake/build/lib/lean")]))
    (work / "Matched.lean").write_text(mixed.CORE_HEADER + bodies)
    compile_module(lean, env, work, "Matched")
    return lean, env, ids


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True, help="signed Norito source package with its pinned sibling dependencies")
    parser.add_argument("--ofuda", type=Path, required=True, help="verified release certificate for this source")
    parser.add_argument("--harness", type=Path, help="current kamotsu lib test observer")
    parser.add_argument("--runner", type=Path, help="current native_kernel_audit executable")
    parser.add_argument("--lean-path", type=Path, default=mixed.core.FORMAL / ".lake/build/lib/lean")
    args = parser.parse_args()
    ofuda = json.loads(args.ofuda.read_bytes())
    harness = args.harness or mixed.dag.lib_test_harness()
    with tempfile.TemporaryDirectory(prefix="makoto-signed-bounds-") as tmp:
        work = Path(tmp).resolve()
        observer = shutil.copy2(harness, work / "observer")
        lean,env,ids = prepare(work, args.lean_path, args.runner)
        for prefix,width in [("sha2",32),("sha512",64)]:
            for rule in (5,4):
                name = f"{prefix}::output_byte#d.spec_wf.{rule}"
                module = qualify_goal(args.package.resolve(), args.ofuda.resolve(), ofuda, observer, name, width, rule, ids, work)
                compile_module(lean, env, work, module)
                print(f"Checked {name} from the released canonical bytes and rejected the false edit.", flush=True)


if __name__ == "__main__":
    main()
