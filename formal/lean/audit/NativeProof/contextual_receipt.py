"""Replay the contextual receipts for signed Norito's failed-writer branch."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import mixed_receipt as mixed
import receipt_identity as identity
import signed_bounds as signed


def writes(ofuda, statements, load):
    eligible = []
    count = 0
    for obligation in ofuda["obligations"]:
        name = obligation["id"]
        cert = json.loads(load(identity.file_key(obligation["evidence"])))
        if cert["translation"] == "contextual":
            count += 1
            line = statements[name].splitlines()[-1].strip()
            if (name.startswith("encoder::write_") and line.startswith(
                    "MakotoPkg.m_encoder.sf_write_state x0_w x0_w x0_out x0_out ")):
                eligible.append(name)
    return eligible, count


def flag_term(raw, names):
    match raw:
        case ["Bool", b] if type(b) is bool:
            return "true" if b else "false"
        case ["Var", i]:
            return names[i]
        case ["App", ["Const", "Makoto.toBool"],
              [["Infix", "Ne", ["App", ["Const", "Makoto.Seq.len"], [["Var", i]]], ["Int", "0"]]]]:
            return f"(Makoto.toBool ((Makoto.Seq.len {names[i]}) ≠ (0 : Int)))"
        case _:
            raise ValueError(f"unsupported source length argument {raw}")


def extract(src):
    ds = src["binders"]
    ids = [i for i, k in ds]
    if (len(set(ids)) != len(ids) or src["names"] != src["spellings"]
            or len(src["rawPremises"]) != src["premises"]):
        raise ValueError("source binder or hypothesis inventory mismatch")
    names = dict(zip(ids, src["names"], strict=True))
    lines = src["statement"].splitlines()
    header = "∀ " + " ".join(f"({names[i]} : {kind})" for i, kind in ds) + ","
    if lines[0] != header or len(lines) != src["premises"] + 2:
        raise ValueError("source binder names or positions changed")
    match src["claim"]:
        case ["App", ["SpecFn", module, fn], [["Var", before], ["Var", after], ["Var", original], ["Var", out], argument]]:
            flag = flag_term(argument, names)
        case _:
            raise ValueError("unexpected source write-state application")
    call = f"MakotoPkg.m_{module}.sf_{fn} {names[before]} {names[after]} {names[original]} {names[out]} {flag}"
    if lines[-1] != "  " + call:
        raise ValueError("original claim and source application disagree")
    reads, branches = [], []
    for i, raw in enumerate(src["rawPremises"]):
        match raw:
            case ["Infix", "Eq", ["Var", alias], ["Proj", ["Var", record], "f_failed"]]:
                reads.append((i, alias, record))
            case ["Infix", "Eq", ["Var", alias], ["Bool", True]]:
                branches.append((i, alias))
    (read_at, alias, record), = reads
    (branch_at, test), = [(i, t) for i, t in branches if t == alias and i > read_at]
    if (lines[1+read_at] != f"  (h{read_at+1} : {names[alias]} = {names[record]}.f_failed) →"
            or lines[1+branch_at] != f"  (h{branch_at+1} : {names[test]} = true) →"):
        raise ValueError("source equalities and ordered hypothesis text disagree")
    if src["matrices"] != [[["-1"]]]:
        raise ValueError("contextual production matrices changed")
    decls = mixed.dag.arr(f"({i},{json.dumps(k)})" for i, k in ds)
    site = (f'⟨{decls},{src["premises"]},{read_at},{branch_at},{alias},{record},"f_failed",'
            f'{test},true,{json.dumps(module)},{json.dumps(fn)},{before},{after},{original},{out}⟩')
    return site, names[record], names[alias], names[original], flag, read_at, branch_at


def body_declarations(definitions):
    # Preserve each complete declaration, including field order and the referenced predicate.
    blocks = definitions.split("\n\n")
    wanted = ("inductive m_payload.T_Layout ", "structure m_encoder.T_Writer ",
              "structure m_text.T_Text ", "def m_payload.sf_wrote ", "def m_encoder.sf_write_state ")
    actual = []
    for prefix in wanted:
        block, = [b for b in blocks if b.startswith(prefix)]
        actual.append(block)
    return "\n\n".join(actual)


def header(definitions, ids):
    return f"""import Matched
import Makoto.Prelude
import audit.NativeProof.ContextualReceipt
import audit.NativeProof.EvidenceRoundtrip
open NativeProof NativeProof.EvidenceReplay NativeProof.ContextualReceipt
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
namespace MakotoPkg
noncomputable section
{body_declarations(definitions)}
end
end MakotoPkg
open MakotoPkg
private theorem failed_write (w : m_encoder.T_Writer) (out : List Int) (flag : Bool)
    (failed : w.f_failed = true) : m_encoder.sf_write_state w w out out flag := by
  simp [m_encoder.sf_write_state,failed]
private def kernel : DirectAffineGoal.Kernel := {signed.kernel_term(ids)}
private def verify (s : Site) (e : Expected) (bs : Bytes) :=
  ContextualReceipt.replay s kernel 2048 EvidenceRead.read e bs
run_cmd checkNativeProofAxioms `failed_write
"""


def render(src, goal_id, base, digest, data, index):
    site, w, t, out, flag, read_at, branch_at = extract(src)
    intro = " ".join([*src["names"], *(f"h{i+1}" for i in range(src["premises"]))])
    e = f"⟨EvidenceSource.profile,{mixed.digest(base)},{json.dumps(goal_id)},{mixed.digest(digest)}⟩"
    extra = ""
    if goal_id == "encoder::write_bool#s2.postcondition.3":
        extra = """theorem controls :
    verify {site with bit := false} expected data = none ∧
    verify {site with field := "f_compact_length"} expected data = none ∧
    verify {site with after := site.alias} expected data = none ∧
    verify {site with aliasAt := site.branchAt} expected data = none ∧
    verify site expected (data ++ [32]) = none ∧
    verify site expected
        ((EvidenceWire.canonical {cert with translation := .bounds}).getD []) = none ∧
    verify site expected
        ((EvidenceWire.canonical {cert with weights := [[0]]}).getD []) = none := by decide +kernel
theorem false_with_live_writer :
    ¬ (∀ (w : m_encoder.T_Writer) (out : List Int), m_encoder.sf_write_state w w out out false) := by
  intro allWrites
  let live : m_encoder.T_Writer := { (default : m_encoder.T_Writer) with f_failed := false, f_pos := 1 }
  have needed := (allWrites live []).2.2 (by decide)
  have bad := needed.1.2.1.1.2.2
  change (1 : Int) ≤ 0 at bad
  omega
run_cmd checkNativeProofAxioms `controls
run_cmd checkNativeProofAxioms `false_with_live_writer
"""
        head, claim = src["statement"].rsplit("\n", 1)
        negated = head + "\n  ¬ (" + claim.strip() + ")"
        extra += f"""set_option linter.unusedVariables false in
theorem false_negated_statement : ¬ ({negated}) := by
  intro edited
  let failed : m_encoder.T_Writer := {{ (default : m_encoder.T_Writer) with f_failed := true }}
  have rejected := edited failed [] false true (by decide) (by
    constructor
    · decide
    · constructor
      · decide
      · intro i lo hi
        change i < 0 at hi
        omega) rfl rfl
  exact rejected (failed_write _ _ _ rfl)
run_cmd checkNativeProofAxioms `false_negated_statement
"""
    return f"""namespace Write{index}
private def site : Site := {site}
private def expected : Expected := {e}
private def data : Bytes := {mixed.dag.arr(map(str,data))}
private def cert : Cert := ⟨expected,.contextual,[],[],[],[[1]],false⟩
private theorem decoded : EvidenceRead.read data = some cert :=
  EvidenceRoundtrip.read_canonical cert data (by decide) (by decide) (by decide +kernel)
theorem observed : verify site expected data = some () := by
  unfold verify ContextualReceipt.replay
  rw [EvidenceRead.replay_eq cert _ _ _ _ _ decoded]
  decide +kernel
set_option linter.unusedVariables false in
theorem released_statement : {src["statement"]} := by
  intro {intro}
  exact ContextualReceipt.checked_bytes site kernel 2048 EvidenceRead.read expected data observed
    (fun _ => {w}) (fun _ => {t}) (fun _ => {out}) {flag}
    m_encoder.T_Writer.f_failed m_encoder.sf_write_state failed_write h{read_at+1} h{branch_at+1}
run_cmd checkNativeProofAxioms `observed
run_cmd checkNativeProofAxioms `released_statement
{extra}end Write{index}
"""


def prepare_cases(ofuda, archive, inv, ids):
    load = lambda key: (archive.with_suffix(".evidence") / key).read_bytes()
    identity.check(ofuda, inv, load)
    _, _, goals, base = identity.domain_inputs(inv["definitions"], inv["statements"], ofuda["toolchain"])
    statements = dict(inv["statements"])
    selected, total = writes(ofuda, statements, load)
    if not selected or not set(selected).issubset(inv["selections"]):
        raise ValueError("batch observer did not return all matching signed contextual goals")
    obligations = {o["id"]: o for o in ofuda["obligations"]}
    cases = []
    for index, goal_id in enumerate(selected):
        src = inv["selections"][goal_id]
        if src["statement"] != statements[goal_id]:
            raise ValueError("selected and ordered original statements differ")
        data = load(identity.file_key(obligations[goal_id]["evidence"]))
        if json.loads(data)["weights"] != [[1]]:
            raise ValueError("unexpected contextual weights")
        cases.append(render(src, goal_id, base, dict(goals)[goal_id], data, index))
    return header(inv["definitions"], ids), cases, total


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--package", type=Path, required=True)
    p.add_argument("--ofuda", type=Path, required=True)
    p.add_argument("--harness", type=Path)
    p.add_argument("--runner", type=Path)
    p.add_argument("--lean-path", type=Path, default=mixed.core.FORMAL / ".lake/build/lib/lean")
    args = p.parse_args()
    archive = args.ofuda.resolve()
    ofuda = json.loads(archive.read_bytes())
    with tempfile.TemporaryDirectory(prefix="makoto-contextual-") as tmp:
        work = Path(tmp)
        harness = shutil.copy2(args.harness or mixed.dag.lib_test_harness(), work/"observer")
        names = [o["id"] for o in ofuda["obligations"] if o["id"].startswith("encoder::write_")
                 and ".postcondition." in o["id"]
                 and json.loads((archive.with_suffix(".evidence") / identity.file_key(o["evidence"])).read_bytes())["translation"] == "contextual"]
        # The batch carries the original declarations and the real matrices regenerated by Rust.
        request = work/"goals.json"
        trace = work/"inventory.json"
        env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(args.package.resolve()), MAKOTO_AUDIT_GOALS=str(request),
                   MAKOTO_AUDIT_TRACE=str(trace), MAKOTO_AUDIT_SELECTOR="contextual")
        request.write_text(json.dumps(names))
        subprocess.run([harness, "--exact", identity.OBSERVER, "--ignored"], env=env, check=True)
        inv = json.loads(trace.read_bytes())
        lean, lean_env, ids = signed.prepare(work, args.lean_path, args.runner)
        prefix, cases, total = prepare_cases(ofuda, archive, inv, ids)
        (work/"ContextualWrites.lean").write_text(prefix + "".join(cases))
        signed.compile_module(lean, lean_env, work, "ContextualWrites")
        print(f"Verified {len(cases)} failed-writer statements and their matrices among {total} signed contextual receipts.")


if __name__ == "__main__":
    main()
