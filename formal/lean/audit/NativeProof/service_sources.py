"""Independently prove the original bounds and contiguous goals of a services release.

Use a disposable package, its Ofuda and the matching compiler and test harness.
The proof uses only the original hypotheses. It never consumes a prepared goal,
a branch matrix or the Rust recognizer's choice of a split.
"""
import argparse
from functools import cache
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import bounds_sources
import cross_profile
import receipt_identity as identity
import statement_syntax as syntax

# Source tree -> package, number and digest of the ordered bounds statements.
PINS = {
    "sha256:1a09df752980598c65061c66263f76e65edd500989eb288ac7d681a17c783efa":
        ("split", 28, "sha256:356af53d22e3818e056751562baf1c4eadc60deb7f4e86b80879ec39048db7a2"),
    "sha256:134dbdce9fd195fd5a49ba5e6273cfe3b219ae5b85ce9b5cde8863136b1fe8a4":
        ("fees", 62, "sha256:1093786b984899a6d59ae49dee502c50036eb52bb3558aff48548050aea0ce99"),
    "sha256:7e7a39686da1f42b885fcdbbb7d94e10d9b22c4df239864f1b75c90ab375e426":
        ("settlement", 1, "sha256:b2476df70ba162c47f24118921e05df50791f57ae7f5e3f24f9238758cbeb2dd"),
    "sha256:69dfd2adee954523d9842216d171674026e4c285fc811d0f18c1d7e0df328709":
        ("echo", 6, "sha256:66bad541b4d21868dd227d9ae7b486e5be706102484ed7f8cdfca08035c53f39"),
}

# Each obligation has its own original conclusion. Preserve their release order.
SITES = ("split::merge#s7.precondition.2", "split::merge#s7.precondition.3",
         "split::merge#s8.precondition.2")


def cases(manifest, inventory, load):
    if (manifest["assumptions"] or any(o["axioms"] for o in manifest["obligations"])
            or manifest["toolchain"]["saniwa_profile"] != identity.PROFILE_4):
        raise ValueError("expected an assumption-free profile-4 release")
    statements = [(name, stmt) for name, _, _, _, stmt, _ in inventory["goals"]]
    identity.check(manifest, {"definitions": inventory["definitions"], "statements": statements}, load)
    pin = PINS.get(manifest["sources"]["tree"])
    if pin is None:
        raise ValueError("unrecognized service source tree")
    bounds, contiguous, sites = [], [], []
    expected = SITES if pin[0] == "split" else ()
    for row, obligation in zip(inventory["goals"], manifest["obligations"], strict=True):
        data = load(identity.file_key(obligation["evidence"]))
        cert = json.loads(data)
        if cert["profile"] == identity.CONTIGUOUS:
            contiguous.append(row)
        if cert["translation"] == "bounds":
            sites.append((row[0], obligation["goal"]))
            witness = {"base": manifest["base"], "id": row[0], "goal": obligation["goal"],
                       "translation": "bounds", "weights": [[1]], "profile": identity.PROFILE_4}
            if row[0] in expected[:2]:
                witness.update(prepared=True, profile=identity.CONTIGUOUS)
            else:
                bounds.append(row)
            if data != identity.canonical(witness):
                raise ValueError(f"unexpected bounds witness for {row[0]}")
    bounds_sources.check_sites(pin, sites)
    if tuple(r[0] for r in contiguous) != expected:
        raise ValueError("unexpected contiguous obligation inventory")
    return pin, bounds, contiguous


def controls(manifest, inventory, load):
    """Recompute the evidence address so each change reaches its own check."""
    obligations = manifest["obligations"]
    seen = set()
    count = 0
    for i, row in enumerate(obligations):
        cert = json.loads(load(identity.file_key(row["evidence"])))
        if cert["translation"] != "bounds":
            continue
        if cert["profile"] in seen:
            continue
        seen.add(cert["profile"])
        changes = [dict(weights=[[True]]), dict(weights=[[0]]), dict(translation="direct")]
        if cert["profile"] == identity.CONTIGUOUS:
            changes.append(dict(profile=identity.PROFILE_4))
        else:
            changes.append(dict(prepared=True))
        for change in changes:
            data = identity.canonical(dict(cert, **change))
            digest = identity.tagged("evidence", data)
            altered = list(obligations)
            altered[i] = dict(row, evidence=digest)

            def read(key):
                return data if key == identity.file_key(digest) else load(key)

            try:
                cases(dict(manifest, obligations=altered), inventory, read)
            except ValueError:
                count += 1
            else:
                raise ValueError(f"accepted altered receipt for {row['id']}: {change}")
    print(f"Rejected {count} changed service receipts.", flush=True)


def tactic(row):
    name, _, premises, claim, _, _ = row
    if claim in premises:
        return "intros; assumption"
    if name in ("fees::charge#s15.refinement.1", "fees::charge#s15.postcondition.2"):
        return "intros; subst_vars; simp only at *; omega"
    if name.startswith("main::") and ".refinement." in name:
        return "intros; subst_vars; first | assumption | decide +kernel | omega"
    return "intros; first | assumption | (left; rfl) | omega"


def proof(bounds, contiguous):
    text = """import Defs
import Makoto.V2
import audit.NativeProof.ContiguousSplice
import audit.NativeProof.AxiomCheck

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace ServiceGoals
"""
    for i, row in enumerate(bounds):
        text += f"""
theorem bound{i} : {row[4]} := by
  {tactic(row)}

run_cmd checkNativeProofAxioms `ServiceGoals.bound{i}
"""
    if not contiguous:
        return text + "\nend ServiceGoals\n"
    finish = (
        "rw [left, right]\n  exact h29",
        "rw [left, right]\n  exact h30",
        "rw [left, right, h5, oldLeft, oldRight]\n  exact h31",
    )
    for i, ((_, _, premises, _, stmt, _), conclusion) in enumerate(zip(contiguous, finish, strict=True)):
        hypotheses = " ".join(f"h{k + 1}" for k in range(len(premises)))
        text += f"""
theorem site{i} : {stmt} := by
  intro src cut before a b n c d l r dst
  intro {hypotheses}
  obtain ⟨_, _, left, right, oldLeft, oldRight, _⟩ :=
    NativeProof.GuardedSplice.contiguous src dst l r a b c d
      ⟨h9, h13, h11.trans h17.symm, h21, h19.trans h15, h27, h28⟩ h32
  simp only [h11, h17] at left right oldLeft oldRight h31
  {conclusion}

run_cmd checkNativeProofAxioms `ServiceGoals.site{i}
"""
    return text + "\nend ServiceGoals\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", required=True, type=Path)
    parser.add_argument("--ofuda", required=True, type=Path)
    parser.add_argument("--verifier", required=True, type=Path)
    parser.add_argument("--policy", type=Path, help="operator policy for signed verification")
    parser.add_argument("--reviews", type=Path, help="detached signatures for the operator policy")
    parser.add_argument("--harness", type=Path, help="matching kamotsu library test executable")
    parser.add_argument("--lean-path", type=Path, default=syntax.FORMAL / ".lake/build/lib/lean")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    pkg, archive = args.package.resolve(strict=True), args.ofuda.resolve(strict=True)
    manifest, digest = cross_profile.verified(pkg, args.verifier, archive, "makoto-linear",
                                              policy=args.policy, reviews=args.reviews)
    print(f"Verified {digest}", flush=True)
    modules = args.lean_path.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="makoto-service-") as tmp:
        work = Path(tmp).resolve()
        harness = shutil.copy2(args.harness or identity.dag.lib_test_harness(), work / "observer")
        trace = work / "syntax.json"
        env = dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(pkg), MAKOTO_AUDIT_TRACE=str(trace))
        subprocess.run([harness, "--exact", syntax.OBSERVER, "--ignored"], env=env, check=True)
        inventory = json.loads(trace.read_bytes())

        # Select from the same bytes used to check the evidence digest.
        @cache
        def load(key):
            return (archive.with_suffix(".evidence") / key).read_bytes()

        pin, bounds, contiguous = cases(manifest, inventory, load)
        if args.mutations:
            controls(manifest, inventory, load)
        rows = bounds + contiguous
        rendered = syntax.render((row[1:4] for row in rows), modules, work)
        for row, result in zip(rows, rendered, strict=True):
            if result != row[4:]:
                raise ValueError(f"original syntax differs for {row[0]}")
        lean = Path(subprocess.check_output(["lake", "env", "which", "lean"],
                                             cwd=syntax.FORMAL, text=True).strip()).parent
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(modules)]))
        for name, src in (("Defs", inventory["definitions"]), ("ServiceGoals", proof(bounds, contiguous))):
            (work / (name + ".lean")).write_text(src, encoding="utf-8")
            subprocess.run([lean / "lean", "-DwarningAsError=true", "-Dlinter.unusedVariables=false",
                            "-o", name + ".olean", name + ".lean"], cwd=work, env=env, check=True)
            subprocess.run([lean / "leanchecker", name], cwd=work, env=env, check=True)
        print(f"{pin[0]}: Lean proofs complete, bounds={pin[1]}, "
              f"contiguous={len(contiguous)}, distinct={len(rows)}.")


if __name__ == "__main__":
    main()
