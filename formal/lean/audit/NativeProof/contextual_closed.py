"""Check exact contextual receipts and independently prove signed closed examples against their definitions."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import mixed_receipt as mixed
import receipt_identity as identity
import signed_bounds as signed


SYMBOL = re.compile(r"MakotoPkg\.(m_\w+\.sf_\w+)")
CONTROL = "encoder::@example15#d.example.2"


def source_proof(name, statement, definitions):
    # Three negated contracts have a directly contradictory conjunct. Reaching it
    # avoids reducing unused recursive calls and a 65,535-element default buffer.
    if name == "payload::@example34#d.example.2":
        return """intro h
  have bad := (h.2.2.2 (by simp [Makoto.toBool])).1
  change (1 : Int) = 0 + 8 at bad
  omega"""
    if name == "text::@example6#d.example.2":
        return """intro h
  have bad := (h.2.2.2.1 (by decide)).1.1
  change (0 : Int) = 1 at bad
  omega"""
    if name == "text::@example8#d.example.2":
        return """intro h
  exact (by decide : ¬ ((0 : Int) < 0)) h.1.1.1.1.1.1"""
    local = set(SYMBOL.findall(statement)) & definitions.keys()
    predicates = sorted(k for k in local if " : Prop :=" in definitions[k].splitlines()[0])
    seen = set()
    while local - seen:
        key = min(local - seen)
        seen.add(key)
        local.update(set(SYMBOL.findall(definitions[key])) & definitions.keys())
    refs = ", ".join("MakotoPkg."+k for k in sorted(local))
    pred_refs = ", ".join("MakotoPkg."+k for k in predicates)
    primitive = (refs + ", " if refs else "") + "Makoto.Seq.len, Makoto.Seq.get"
    choices = ["decide +kernel"]
    if predicates:
        choices.append(f"simp only [{pred_refs}] <;> decide +kernel")
    if refs:
        choices.append(f"simp [{refs}] <;> decide +kernel")
    choices.extend([f"solve | simp [{primitive}] <;> intros <;> omega",
                    f"solve | simp [{primitive}] <;> intros <;> grind",
                    f"solve | simp [{primitive}] <;> decide +kernel"])
    return "first\n  | " + "\n  | ".join(choices)


def imports():
    return """import ClosedData
open NativeProof NativeProof.EvidenceReplay NativeProof.ContextualClosed
set_option maxRecDepth 4096
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false
"""


def declarations(definitions):
    return {m.group(1): block for block in definitions.split("\n\n") if "termination_by" not in block
            and (m := re.match(r"def (\S+) ", block))}


def observe(package, names, harness, work):
    targets = work/"selected.json"
    output = work/"inventory.json"
    targets.write_text(json.dumps(names))
    env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(package), MAKOTO_AUDIT_GOALS=str(targets),
               MAKOTO_AUDIT_TRACE=str(output), MAKOTO_AUDIT_SELECTOR="contextual")
    subprocess.run([harness, "--exact", identity.OBSERVER, "--ignored"], env=env, check=True)
    return json.loads(output.read_bytes())


def selected(ofuda, load):
    translations = {o["id"]: json.loads(load(identity.file_key(o["evidence"])))["translation"]
                    for o in ofuda["obligations"]}
    return [g for g, tag in translations.items() if tag == "contextual" and "::@example" in g]


def extract(ofuda, inv, load):
    identity.check(ofuda, inv, load)
    _, _, digests, base = identity.domain_inputs(inv["definitions"], inv["statements"], ofuda["toolchain"])
    names = selected(ofuda, load)
    if set(inv["selections"]) != set(names):
        raise ValueError("the observer did not return all signed contextual example sites")
    statements = dict(inv["statements"])
    goals = dict(digests)
    obligations = {o["id"]: o for o in ofuda["obligations"]}
    cases = []
    open_sites = []
    for name in names:
        src = inv["selections"][name]
        if src["statement"] != statements[name]:
            raise ValueError(f"original and signed statement differ for {name}")
        if src["binders"] or src["premises"]:
            open_sites.append(name)
            continue
        matrices = src["matrices"]
        match matrices:
            case [[["-1", *zeros]]] if all(z == "0" for z in zeros):
                width = 1 + len(zeros)
            case _:
                raise ValueError(f"unexpected contextual production matrix for {name}")
        data = load(identity.file_key(obligations[name]["evidence"]))
        if json.loads(data)["weights"] != [[1]]:
            raise ValueError(f"nonunit contextual certificate weights for {name}")
        cases.append((name, src["statement"], goals[name], data, width))
    return base, cases, open_sites


def data_module(base, widths, ids):
    content = f"""import Defs
import Matched
import audit.NativeProof.ContextualClosed
open NativeProof NativeProof.EvidenceReplay NativeProof.ContextualClosed
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
def closedKernel : DirectAffineGoal.Kernel := {signed.kernel_term(ids)}
def closedExpected (name : String) (digest : Bytes) : Expected :=
  ⟨EvidenceSource.profile,{mixed.digest(base)},name,digest⟩
"""
    for width in sorted(widths):
        row = mixed.dag.arr(["-1"] + ["0"]*(width-1))
        content += f"""def matrix{width} : Matrix := [{row}]
theorem verdict{width} : MixedReceipt.invoke closedKernel 2048 matrix{width} [1] = true := by decide +kernel
run_cmd checkNativeProofAxioms `verdict{width}
"""
    return content


def example(index, case, defs):
    name, statement, digest, data, width = case
    proof = source_proof(name, statement, defs)
    body = f"""namespace Closed{index}
private def expected : Expected := closedExpected {json.dumps(name)} {mixed.digest(digest)}
private def bytes : Bytes := {mixed.dag.arr(map(str,data))}
theorem receipt : replay closedKernel matrix{width} expected bytes = some () :=
  replayed _ _ _ _ (by decide) (by decide +kernel) verdict{width}
theorem source : {statement} := by
  {proof}
theorem qualified : decodedReplay closedKernel matrix{width} expected bytes = some () ∧ ({statement}) :=
  ⟨decoded_success _ _ _ _ (by decide) (by decide) receipt,source⟩
run_cmd checkNativeProofAxioms `qualified
"""
    if name == CONTROL:
        body += f"""theorem false_source : ¬ (¬ ({statement})) := fun reject => reject source
set_option maxHeartbeats 4000000 in
theorem malformed : decodedReplay closedKernel matrix{width} expected (bytes ++ [32]) = none := by decide +kernel
theorem wrong_id : decodedReplay closedKernel matrix{width} {{expected with id := expected.id ++ "!"}} bytes = none := by
  have recovered := decoded_candidate _ _ _ _ (by decide) (by decide) receipt
  unfold decodedReplay
  rw [EvidenceRead.replay_eq _ _ _ _ _ _ recovered]
  decide +kernel
run_cmd checkNativeProofAxioms `false_source
run_cmd checkNativeProofAxioms `malformed
run_cmd checkNativeProofAxioms `wrong_id
"""
    return body + f"end Closed{index}\n"


def changes(inv, ofuda, load, cases):
    statements = dict(inv["statements"])
    control = statements[CONTROL]
    blocks = inv["definitions"].split("\n\n")
    at, = [i for i, b in enumerate(blocks) if b.startswith("def m_encoder.sf_write_state ")]
    blocks[at] = blocks[at].split("\n", 1)[0] + "\n  False"
    changed = "\n\n".join(blocks)
    mutated = [(g, f"¬ ({s})" if g == CONTROL else s) for g, s in inv["statements"]]
    for edit in (dict(inv, definitions=changed), dict(inv, statements=mutated)):
        try:
            identity.check(ofuda, edit, load)
        except ValueError:
            continue
        raise ValueError("release identity accepted a changed definition or source proposition")
    if not any(name == CONTROL for name, *_ in cases):
        raise ValueError("the expected false-definition control is missing")
    return changed + f"\ntheorem replaced_definition : ¬ ({control}) := fun h => h\n"


def check_module(lean, env, work, name, source):
    (work/(name+".lean")).write_text(source)
    proc = subprocess.run([lean/"lean", "-DwarningAsError=true", "-Dlinter.unusedVariables=false",
                           "-o", name+".olean", name+".lean"], cwd=work, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        return proc.stdout or f"Lean failed with status {proc.returncode}"
    subprocess.run([lean/"leanchecker", name], cwd=work, env=env, check=True)
    return None


def qualify(lean, env, work, name, source):
    error = check_module(lean, env, work, name, source)
    if error is not None:
        raise ValueError(name + "\n" + error)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--package", type=Path, required=True)
    args.add_argument("--ofuda", type=Path, required=True)
    args.add_argument("--harness", type=Path)
    args.add_argument("--runner", type=Path)
    args.add_argument("--lean-path", type=Path, default=mixed.core.FORMAL/".lake/build/lib/lean")
    a = args.parse_args()
    archive = a.ofuda.resolve()
    ofuda = json.loads(archive.read_bytes())

    def load(key):
        return (archive.with_suffix(".evidence")/key).read_bytes()

    with tempfile.TemporaryDirectory(prefix="makoto-contextual-closed-") as tmp:
        work = Path(tmp).resolve()
        harness = shutil.copy2(a.harness or mixed.dag.lib_test_harness(), work/"observer")
        inv = observe(a.package.resolve(), selected(ofuda, load), harness, work)
        base, cases, open_sites = extract(ofuda, inv, load)
        lean, env, ids = signed.prepare(work, a.lean_path, a.runner)
        qualify(lean, env, work, "Defs", inv["definitions"])
        qualify(lean, env, work, "ChangedDefs", changes(inv, ofuda, load, cases))
        qualify(lean, env, work, "ClosedData", data_module(base, {c[4] for c in cases}, ids))
        defs = declarations(inv["definitions"])
        residual = []
        for start in range(0, len(cases), 48):
            group = list(enumerate(cases[start:start+48], start))
            source = imports() + "".join(example(i, c, defs) for i, c in group)
            error = check_module(lean, env, work, f"ClosedBatch{start}", source)
            if error is not None:
                # Keep individual successes if another original proposition is beyond this proof search.
                for i, case in group:
                    problem = check_module(lean, env, work, f"ClosedSingle{i}", imports()+example(i, case, defs))
                    if problem is not None:
                        residual.append(case[0])
                        print(f"Unqualified {case[0]}\n{problem}", flush=True)
        print(f"Checked {len(cases)-len(residual)}/{len(cases)} closed contextual source statements and receipts. "
              f"Remaining closed cases: {len(residual)}. Examples with original hypotheses or binders: {len(open_sites)}.")
        if residual:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
