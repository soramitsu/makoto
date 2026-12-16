"""Independently prove the bounds-selected propositions of a pinned Norito release.

Run with the verifier and lib-test observer from the same immutable compiler build.
Lean receives the original definitions and statements and never sees the Rust range
inference or the constant matrix. No proof scripts from the input package are run.
"""
import argparse
from functools import cache
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import cross_profile
import receipt_identity as identity
import statement_syntax as syntax


# The ordered (id, goal digest) pins catch a changed goal set even if the total
# stays constant, or a selector change would otherwise silently reduce coverage.
# The first two trees are the signed revisions in tests/native_proofs.rs.
# The third is the reproducible release export in libraries/sources.toml.
PINS = {
    "sha256:96f72271f72daf68df85f85274468884a716c06266a41fbafa200ba87a462f23":
        ("5d44e692", 365, "sha256:3579246de8b3ca2530e7cf8a8f1798fac4de53b0dc7b1a8d8040ae719a90c2aa"),
    "sha256:8f584e38e9aaf70288fbe113d5ff4b922bbc6639e466fb33bd27d4d62d638a5d":
        ("00df9543", 368, "sha256:eaf9e384ef090d8bcf7604a0f4a44c9baa4ee3ca4b08c1f07b17606dfbbbf278"),
    "sha256:e336bb57d6bc27f38c593653498a167552a8f417b2f68fc4e9d23c23ec765c83":
        ("00df9543+234a3df9-examples", 370, "sha256:dba79ef82ab70713b747c2052ff8b8a0f420c97c6a9d75115d54d63a0c6aba8d"),
}
CONTROL = "payload::groups#d.spec_wf.2"


def check_sites(pin, sites):
    revision, count, digest = pin
    if len(sites) != count or identity.tagged("bounds-list", identity.canonical(sites)) != digest:
        raise ValueError(f"changed bounds selector sites or source goals for {revision}")


def check_witness(manifest, obligation, data):
    # Compare exact bytes. In particular booleans, floats and zero weights never
    # stand in for the sole integer weight, even with a new evidence digest.
    expected = {"base": manifest["base"], "goal": obligation["goal"], "id": obligation["id"],
                "profile": identity.PROFILE, "translation": "bounds", "weights": [[1]]}
    if (data != identity.canonical(expected)
            or identity.tagged("evidence", data) != obligation["evidence"]):
        raise ValueError(f"unexpected bounds witness for {obligation['id']}")


def selected(manifest, inventory, load):
    if (manifest["assumptions"] or any(o["axioms"] for o in manifest["obligations"])
            or manifest["toolchain"]["saniwa_profile"] != identity.PROFILE):
        raise ValueError("expected an assumption-free makoto-linear/3 release")
    pin = PINS.get(manifest["sources"]["tree"])
    if pin is None:
        raise ValueError("not a qualified Norito source tree")
    goals = inventory["goals"]
    statements = [(name, statement) for name, _, _, _, statement, _ in goals]
    identity.check(manifest, {"definitions": inventory["definitions"], "statements": statements}, load)
    cases = []
    for row, obligation in zip(goals, manifest["obligations"], strict=True):
        data = load(identity.file_key(obligation["evidence"]))
        if json.loads(data)["translation"] == "bounds":
            check_witness(manifest, obligation, data)
            cases.append((obligation, row))
    check_sites(pin, [(o["id"], o["goal"]) for o, _ in cases])
    return pin, cases


def reconstruct(cases, modules, work):
    # Each printed statement includes every original premise in order. Rebuild
    # from the unsimplified AST, independently of the production statement writer.
    inputs = [(bs, ps, claim) for _, (_, bs, ps, claim, _, _) in cases]
    results = syntax.render(inputs, modules, work)
    for (_, (name, _, _, _, statement, names)), result in zip(cases, results, strict=True):
        if result != [statement, names]:
            raise ValueError(f"original syntax differs from the published proposition for {name}")


def proof(name):
    if name in ("frame::write_header#s40.spec_wf.17", "frame::write_header#s40.spec_wf.18",
                "frame::write_header#s40.spec_wf.19"):
        bound = "headerLength h90.1 h97 h99 h100"
        result = {
            "17": bound,
            "18": f"⟨by decide, Int.le_trans (by decide : (23 : Int) + 8 ≤ 40) ({bound})⟩",
            "19": f"headerByte ({bound}) h110",
        }[name.rsplit(".", 1)[1]]
        return "intros; expose_names; exact " + result
    if name == "simdutf8::equal_mask#d.refinement.1":
        return "intros; apply complementOr"
    if name == "frame::nibble#d.refinement.1":
        return "intros; exact ⟨Makoto.Word.le_bxor (by decide), Makoto.Word.bxor_le (by decide)⟩"
    if name == "frame::nibble#d.spec_wf.2":
        return "intros; simp only [lowNibble, Makoto.Seq.len_cons, Makoto.Seq.len_nil]; omega"
    if name.startswith(("frame::crc64_xz#", "frame::extend_crc#")) and ".bounds." in name:
        return "intros; simp only [lowNibble] at *; omega"
    if name.startswith("literal::digit#") and ".overflow." in name:
        return "intros; simp only [lowDigit] at *; omega"
    if name == "payload::put_prefix#s21.overflow.1":
        return "intros; simp only [lowPrefix] at *; omega"
    return "first | omega | ukehi_auto | ukehi_bits | decide +kernel"


def controls(manifest, pin, cases, load, modules, work):
    def refuse(fn, *args):
        try:
            fn(*args)
        except ValueError:
            return
        raise ValueError(f"{fn.__name__} accepted a changed input")

    sites = [(o["id"], o["goal"]) for o, _ in cases]
    refuse(check_sites, pin, sites[:-1])
    refuse(check_sites, pin, [sites[1], sites[0], *sites[2:]])
    obligation, row = next(c for c in cases if c[0]["id"] == CONTROL)
    cert = json.loads(load(identity.file_key(obligation["evidence"])))
    for change in ({"weights": [[0]]}, {"weights": [[True]]}, {"translation": "direct"},
                   {"goal": sites[0][1]}, {"id": sites[0][0]}):
        data = identity.canonical(dict(cert, **change))
        altered = dict(obligation, evidence=identity.tagged("evidence", data))
        refuse(check_witness, manifest, altered, data)

    # Strengthen the conclusion on the raw AST, independently reprint it and
    # prove its negation at a value satisfying every premise of the real goal.
    _, binders, premises, claim, original, names = row
    if claim[:2] != ["Infix", "Ge"] or claim[3] != ["Int", "0"]:
        raise ValueError("unexpected quotient control")
    wrong = [*claim[:3], ["Int", "2"]]
    (changed, renamed), = syntax.render([(binders, premises, wrong)], modules, work)
    if renamed != names or changed == original:
        raise ValueError("the raw false bound did not change the original claim")
    return f"""
theorem false_quotient : ¬ ({changed}) := by
  intro accepted
  have impossible := accepted 128 (by decide) (by decide)
  revert impossible
  decide
run_cmd checkFoundations `false_quotient
"""


def source(cases, extra):
    lines = [Path(__file__).with_name("BoundsSources.lean.in").read_text(), extra]
    for index, (_, (name, _, _, _, statement, _)) in enumerate(cases):
        lines.append(f"-- {name}\ntheorem B{index} : {statement} := by\n  {proof(name)}")
    # Collect after elaboration so the kernel can process independent proofs in parallel.
    for index in range(len(cases)):
        lines.append(f"run_cmd checkFoundations `B{index}")
    return "\n".join(lines) + "\n"


def compile_checked(lean, modules, work, name, content):
    (work / (name + ".lean")).write_text(content)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(modules)]))
    subprocess.run([lean / "lean", "-j3", "-DwarningAsError=true", "-Dlinter.unusedVariables=false",
                    "-o", name + ".olean", name + ".lean"], cwd=work, env=env, check=True)
    subprocess.run([lean / "leanchecker", name], cwd=work, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--ofuda", type=Path, required=True)
    parser.add_argument("--verifier", type=Path, required=True)
    parser.add_argument("--harness", type=Path, help="matching kamotsu library test executable")
    parser.add_argument("--lean-path", type=Path, default=syntax.FORMAL / ".lake/build/lib/lean")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    package = args.package.resolve(strict=True)
    archive = args.ofuda.resolve(strict=True)
    modules = args.lean_path.resolve(strict=True)
    manifest, digest = cross_profile.verified(package, args.verifier, archive, "makoto-linear")
    print(f"Verified {digest}", flush=True)

    @cache
    def load(key):
        return (archive.with_suffix(".evidence") / key).read_bytes()

    with tempfile.TemporaryDirectory(prefix="makoto-bounds-sources-") as tmp:
        work = Path(tmp).resolve()
        harness = shutil.copy2(args.harness or identity.dag.lib_test_harness(), work / "observer")
        trace = work / "syntax.json"
        env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(package), MAKOTO_AUDIT_TRACE=str(trace))
        subprocess.run([harness, "--exact", syntax.OBSERVER, "--ignored"], env=env, check=True)
        inventory = json.loads(trace.read_bytes())
        pin, cases = selected(manifest, inventory, load)
        reconstruct(cases, modules, work)
        print(f"Matched {len(cases)} bounds receipts to original Ukehi syntax on {pin[0]}.", flush=True)
        extra = controls(manifest, pin, cases, load, modules, work) if args.mutations else ""
        lean = Path(subprocess.check_output(["lake", "env", "which", "lean"],
                                             cwd=syntax.FORMAL, text=True).strip()).parent
        compile_checked(lean, modules, work, "Defs", inventory["definitions"])
        compile_checked(lean, modules, work, "Bounds", source(cases, extra))
        print(f"Lean independently proved {len(cases)}/{pin[1]} bounds-selected propositions on {pin[0]}.")
        if args.mutations:
            print("Rejected seven inventory and receipt controls and proved the changed quotient false.")


if __name__ == "__main__":
    main()
