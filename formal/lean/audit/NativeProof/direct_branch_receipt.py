"""Prove the two-branch signed direct receipt of sha2::load_words under its complete Ukehi statement."""
import argparse
import copy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from fixture_cli import rehearsal_flags

import direct_closure as closure
import direct_closure_base as base
import receipt_identity as identity
import recursive_domains as modules
import signed_bounds as signed
import statement_syntax


SITE = "sha2::load_words#d.spec_wf.1"

# Source facts for the emitted rows, keyed by the full vector in projected
# column order. Each row proof receives only its own arithmetic fact.
PORTS = {
    (0, 1, 0): ("lengthRow", "0 ≤ l", "hlen"),
    (16, 0, -1): ("upperRow", "n ≤ 16", "bounds.2"),
    (0, 0, 1): ("lowerRow", "0 ≤ n", "bounds.1"),
    (-1, 0, 1): ("positiveRow", "1 ≤ n", "positive"),
    (0, 0, -1): ("deniedLowerRow", "n ≤ 0", "branch"),
    (-18, 0, 1): ("deniedUpperRow", "18 ≤ n", "branch"),
}


def literal(values):
    return "[" + ",".join(str(x) for x in values) + "]"


def matrix(rows):
    return literal(literal(r) for r in rows)


def row_cover(rows, name):
    references = []
    for row in rows:
        lemma, _, fact = PORTS[tuple(row)]
        references.append("    · exact " + lemma + " l n " + fact)
    return f"""    refine ⟨{name}.map Prefix.rowOf, by simp [rows, Prefix.concrete], ?_⟩
    intro r hr
    simp only [{name}, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with {" | ".join("rfl" for _ in rows)}
{chr(10).join(references)}"""


def proof(goal, graph, manifest, ob, blob, kernel_ids):
    site, _, _, _, printed, binder_names = goal
    cert = json.loads(blob)
    if (site != SITE or graph["columns"] != [0, 1] or graph["included"] != [False, True, True]
            or len(graph["branches"]) != 2 or len(cert["weights"]) != 2
            or binder_names != ["x0_block", "x0_n"]):
        raise ValueError("unexpected source ports, projection or branch count")
    first, second = [[[identity.dag.integer(k) for k in row] for row in branch] for branch in graph["branches"]]
    a, b = cert["weights"]
    changed = copy.deepcopy(cert)
    if a[-1] != 1 or first[-1] != [0, 0, -1]:
        raise ValueError("missing expected signed control row and last active weight")
    changed["weights"][0][-1] = 0
    wrong = copy.deepcopy(first)
    wrong[-1][-1] = 1
    changed_bytes = identity.canonical(changed)
    port_proofs = []
    for row, (name, fact, _) in PORTS.items():
        port_proofs.append(f"""private theorem {name} (l n : Int) (h : {fact}) :
    0 ≤ value (Prefix.rowOf {literal(row)}) [l,n] := by
  simp [Prefix.rowOf, value, dot]
  omega""")
    return f"""import audit.NativeProof.DirectBranchReceipt
import SignedDefs
import Matched
open NativeProof EvidenceReplay DirectBranchReceipt
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false

namespace LoadWords
private def kernel : DirectAffineGoal.Kernel := {signed.kernel_term(kernel_ids)}
private def e : Expected := ⟨EvidenceSource.profile,{signed.mixed.digest(manifest["base"])},{json.dumps(site)},{signed.mixed.digest(ob["goal"])}⟩
private def bytes : Bytes := {literal(blob)}
private def first : List (List Int) := {matrix(first)}
private def second : List (List Int) := {matrix(second)}
private def rows : Branches := Prefix.concrete [first,second]
private def m : Matrix := {matrix(first)}
private def nMatrix : Matrix := {matrix(second)}
private def a : Weights := {literal(a)}
private def b : Weights := {literal(b)}
private theorem packed : EvidenceWire.canonical (certificate e a b) = some bytes := by decide +kernel
private theorem secondRan : MixedReceipt.invoke kernel 1024 nMatrix b = true := by decide +kernel
theorem accepted : MixedReceipt.replayPrepared (some (2,rows)) kernel 1024 EvidenceRead.read e bytes = some () := by
  rw [verdict _ _ _ _ _ _ a b m nMatrix rfl rfl (by decide) packed (by rfl), secondRan]
  have firstRan : MixedReceipt.invoke kernel 1024 m a = true := by decide +kernel
  rw [firstRan] <;> rfl

{chr(10).join(port_proofs)}

private theorem successor_positive (n : Int) (lo : 0 ≤ n) (nz : n ≠ 0) : 1 ≤ n := by omega
private theorem failed_lower (n : Int) (h : ¬ 0 ≤ n-1) : n ≤ 0 := by omega
private theorem failed_upper (n : Int) (h : ¬ n-1 ≤ 16) : 18 ≤ n := by omega

theorem cover (l n : Int) (hlen : 0 ≤ l) (bounds : 0 ≤ n ∧ n ≤ 16) (nz : n ≠ 0)
    (denied : ¬ (0 ≤ n-1 ∧ n-1 ≤ 16)) : Covered [l,n] rows := by
  have positive := successor_positive n bounds.1 nz
  by_cases lower : 0 ≤ n-1
  · have branch := failed_upper n (fun high => denied ⟨lower,high⟩)
{row_cover(second, "second")}
  · have branch := failed_lower n lower
{row_cover(first, "first")}

theorem printed : {printed} := by
  intro x0_block x0_n _h1 h2 h3
  apply Classical.byContradiction
  intro denied
  exact refutes _ _ [Makoto.Seq.len x0_block, x0_n] rows _ _ accepted
    (cover _ _ (by simp [Makoto.Seq.len]) h2 h3 denied)

private def changedWeight : Weights := {literal(changed["weights"][0])}
private def changedBytes : Bytes := {literal(changed_bytes)}
theorem refusedWeight : MixedReceipt.replayPrepared (some (2,rows)) kernel 1024 EvidenceRead.read e changedBytes = none := by
  have enc : EvidenceWire.canonical (certificate e changedWeight b) = some changedBytes := by decide +kernel
  rw [verdict _ _ _ _ _ _ changedWeight b m nMatrix rfl rfl (by decide) enc (by rfl)]
  have no : MixedReceipt.invoke kernel 1024 m changedWeight = false := by decide +kernel
  rw [no] <;> rfl

private def wrongSign : List (List Int) := {matrix(wrong)}
private def wrongMatrix : Matrix := {matrix(wrong)}
theorem refusedSign :
    MixedReceipt.replayPrepared (some (2,Prefix.concrete [wrongSign,second])) kernel 1024 EvidenceRead.read e bytes = none := by
  rw [verdict _ _ _ _ _ _ a b wrongMatrix nMatrix rfl rfl (by decide) packed (by rfl)]
  have no : MixedReceipt.invoke kernel 1024 wrongMatrix a = false := by decide +kernel
  rw [no] <;> rfl

run_cmd checkNativeProofAxioms `LoadWords.accepted
run_cmd checkNativeProofAxioms `LoadWords.cover
run_cmd checkNativeProofAxioms `LoadWords.printed
run_cmd checkNativeProofAxioms `LoadWords.refusedWeight
run_cmd checkNativeProofAxioms `LoadWords.refusedSign
end LoadWords
"""


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for opt in ("package", "archive", "artifact", "verifier", "harness", "runner"):
        cli.add_argument("--" + opt, type=Path, required=True)
    cli.add_argument("--lean-path", type=Path, default=identity.dag.FORMAL / ".lake/build/lib/lean")
    cli.add_argument("--save-proof", type=Path, help="retain the checked release-specific Lean module")
    args = cli.parse_args()
    package, archive, artifact, verifier, harness, runner, path = (p.resolve(strict=True) for p in
        (args.package, args.archive, args.artifact, args.verifier, args.harness, args.runner, args.lean_path))
    with tempfile.TemporaryDirectory(prefix="makoto-direct-branch-") as tmp:
        work = Path(tmp).resolve()
        cmd = [verifier, "--package", package, "verify", *rehearsal_flags(verifier), archive, artifact]
        subprocess.run(cmd, check=True, cwd=work)
        base.observe(harness, statement_syntax.OBSERVER, package, archive, work / "syntax")
        base.observe(harness, closure.OBS, package, archive, work / "graphs")
        raw = json.loads((work / "syntax").read_bytes())
        statement_syntax.audit(raw, archive, path, work)
        graph = base.direct_graphs(work / "graphs")[SITE]
        manifest = json.loads(archive.read_bytes())
        ob, = [o for o in manifest["obligations"] if o["id"] == SITE]
        goal, = [g for g in raw["goals"] if g[0] == SITE]
        if graph["evidence"] != ob["evidence"]:
            raise ValueError("direct observer replayed a different receipt")
        blob = (archive.with_suffix(".evidence") / identity.file_key(ob["evidence"])).read_bytes()
        lean, env, ids = signed.prepare(work, path, runner)
        modules.run_module(lean, env, work, "SignedDefs", raw["definitions"], library=True)
        source = proof(goal, graph["graph"], manifest, ob, blob, ids)
        modules.run_module(lean, env, work, "SignedBranch", source)
        if args.save_proof:
            args.save_proof.write_text(source)
        print(f"{SITE}: {ob['evidence']}; Ofuda sha256:{sha256(archive.read_bytes()).hexdigest()}")
        print("Checked exact bytes, both native Core verdicts, complete source cover, original proposition and two refusals.")


if __name__ == "__main__":
    main()
