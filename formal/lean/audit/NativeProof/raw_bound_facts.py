"""Replay the signed payload quotient obligations using their original nonnegative premise."""
import argparse
import json
from pathlib import Path
import shutil
import tempfile

import mixed_receipt as mixed
import mixed_statement
import signed_bounds as signed

GOALS = ("payload::groups#d.spec_wf.2", "payload::var_bytes#d.spec_wf.5")


def qualify_goal(package, archive, ofuda, harness, goal_id, work, ids):
    src, base, digest, data = signed.observe(package, archive, ofuda, harness, goal_id, work)
    with_list = goal_id == GOALS[1]
    parameters = ["x0_data", "x0_at", "x0_value"] if with_list else ["x0_value"]
    carriers = ["List Int", "Int", "Int"] if with_list else ["Int"]
    index, count = (1, 5) if with_list else (0, 2)
    if (src["names"] != parameters or src["spellings"] != parameters
            or [k for _, k in src["binders"]] != carriers or src["premises"] != count
            or len(src["rawPremises"]) != count):
        raise ValueError(f"unexpected original binder or premise layout for {goal_id}")
    names = dict(zip([i for i, _ in src["binders"]], parameters, strict=True))
    value = ["Var", src["binders"][-1][0]]
    zero, cutoff = ["Int", "0"], ["Int", "128"]
    fact = ["Infix", "Ge", value, zero]
    quotient = ["Infix", "Div", value, cutoff]
    claim = ["Infix", "Ge", quotient, zero]
    if src["rawPremises"][index] != fact or src["claim"] != claim:
        raise ValueError("ordered premise or quotient expression differs from Ukehi")
    printed = src["statement"].splitlines()
    actual = mixed_statement.term(claim, names)
    premise = mixed_statement.term(fact, names)
    if (printed[-1] != "  "+actual.text or printed[index+1] != f"  (h{index+1} : {premise.text}) →"
            or len(printed) != count+2):
        raise ValueError("selected raw premise and claim differ from the released statement")
    edited = mixed_statement.term(["Infix", "Ge", quotient, ["Int", "2"]], names)
    other = mixed_statement.term(["Infix", "Le", value, zero], names)
    equivalent = mixed_statement.term(["Infix", "Le", zero, value], names)
    false_goal = "\n".join([*printed[:-1], "  "+edited.text])
    typed = "x0_data x0_at x0_value" if with_list else "x0_value"
    signature = "(x0_data : List Int) (x0_at x0_value : Int)" if with_list else "(x0_value : Int)"
    frame = ("| 0 => .seq 0 x0_data | 1 => .num x0_at | _ => .num x0_value"
             if with_list else "| _ => .num x0_value")
    cases = "\n".join(f"  | {n} => cases atPos; rfl" for n in range(len(parameters)))
    ds = mixed.dag.arr(f"({mixed.core.natural(i)},{'.list 0' if kind == 'List Int' else '.int'})"
                       for i, kind in src["binders"])
    proved_args = " ".join(f"h{n}" for n in range(1,count+1))
    if with_list:
        example = """have impossible := allArgs [128] 0 128 (by
    intro i lo hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    decide) (by decide) (by decide) (by decide) (by decide)"""
    else:
        example = "have impossible := allArgs 128 (by decide) (by decide)"
    proof = f"""import Matched
import audit.NativeProof.RawBoundFacts
import audit.NativeProof.EvidenceRoundtrip
open NativeProof NativeProof.EvidenceReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
private def ds : List MixedDeclarations.Decl := {ds}
private def fact : RawGround.Raw := {premise.lean}
private def claim : RawGround.Raw := {actual.lean}
private def kernel : DirectAffineGoal.Kernel := {signed.kernel_term(ids)}
private def expected : Expected := ⟨EvidenceSource.profile,{mixed.digest(base)},{json.dumps(goal_id)},{mixed.digest(digest)}⟩
private def bytes : Bytes := {mixed.dag.arr(map(str, data))}
private def cert : Cert := ⟨expected,.bounds,[],[],[],[[1]],false⟩
private def replay (i : Nat) (p : Option RawGround.Raw) (t : RawGround.Raw) (bs : Bytes) :=
  RawBoundFacts.replay ds {count} i p t 16 kernel 2048 EvidenceRead.read expected bs
private theorem decoded : EvidenceRead.read bytes = some cert :=
  EvidenceRoundtrip.read_canonical cert bytes (by decide) (by decide) (by decide +kernel)
theorem observed : replay {index} (some fact) claim bytes = some () := by
  unfold replay RawBoundFacts.replay
  rw [EvidenceRead.replay_eq cert _ _ _ _ _ decoded]
  decide +kernel
theorem source_claim (rho : Nat → BinderRead.Source α) (typed : MixedDeclarations.Typed ds rho)
    (given : DirectFormula.original 18 fact (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    DirectFormula.original 17 claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  apply RawBoundFacts.checked_bytes _ _ _ _ _ _ _ _ _ _ _ observed rho typed
  intro p hp
  cases hp
  exact given
private def inputs {signature} : Nat → BinderRead.Source Int
  {frame}
private theorem wellTyped {signature} : MixedDeclarations.Typed ds (inputs {typed}) := by
  intro p id t atPos _
  match p with
{cases}
  | n+{len(parameters)} => simp [ds] at atPos
theorem released_statement : {src['statement']} := by
  intro {typed} {proved_args}
  have result := source_claim (inputs {typed}) (wellTyped {typed}) (by
    change RawGround.combine (RawGround.evaluator RawGround.sourceInstruction) .ge (.z x0_value) (.z 0) = _
    rw [RawGround.integer_source]
    simp [RawGround.intSource,h{index+1}])
  change RawGround.combine (RawGround.evaluator RawGround.sourceInstruction) .ge (.z (x0_value / 128)) (.z 0) = _ at result
  rw [RawGround.integer_source] at result
  simpa only [RawGround.intSource,Option.some.injEq,RawGround.V.p.injEq,decide_eq_true_eq] using result
theorem controls :
    replay {index} none claim bytes = none ∧
    replay {index} (some {other.lean}) claim bytes = none ∧
    replay {count} (some fact) claim bytes = none ∧
    replay {index} (some fact) {edited.lean} bytes = none ∧
    replay {index} (some fact) claim (bytes ++ [32]) = none ∧
    RawBoundFacts.establish ds {count} {index} 16 (some {equivalent.lean}) claim = true := by decide +kernel
theorem false_strengthening : ¬ ({false_goal}) := by
  intro allArgs
  {example}
  revert impossible
  decide
run_cmd checkNativeProofAxioms `observed
run_cmd checkNativeProofAxioms `source_claim
run_cmd checkNativeProofAxioms `released_statement
run_cmd checkNativeProofAxioms `controls
run_cmd checkNativeProofAxioms `false_strengthening
"""
    module = "VarBytes" if with_list else "Groups"
    (work/(module+".lean")).write_text(proof)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", required=True, type=Path)
    parser.add_argument("--ofuda", required=True, type=Path)
    parser.add_argument("--harness", type=Path)
    parser.add_argument("--runner", type=Path, help="native_kernel_audit executable for pinned checker extraction")
    parser.add_argument("--lean-path", type=Path, default=mixed.core.FORMAL/".lake/build/lib/lean")
    args = parser.parse_args()
    pkg, archive = args.package.resolve(), args.ofuda.resolve()
    ofuda = json.loads(archive.read_bytes())
    with tempfile.TemporaryDirectory(prefix="makoto-quotient-facts-") as tmp:
        work = Path(tmp).resolve()
        harness = shutil.copy2(args.harness or mixed.dag.lib_test_harness(), work/"observer")
        lean, env, ids = signed.prepare(work, args.lean_path, args.runner)
        for goal_id in GOALS:
            name = qualify_goal(pkg, archive, ofuda, harness, goal_id, work, ids)
            signed.compile_module(lean, env, work, name)
            print(f"Verified the original {goal_id} from its selected source premise and released bounds certificate.")


if __name__ == "__main__":
    main()
