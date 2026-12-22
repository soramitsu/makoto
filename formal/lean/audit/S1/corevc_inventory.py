"""Recheck the receipt inventory, direct recursion and loop soundness bridges."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import corevc_native as direct

ROOT = "CoreVCNativeInventory"
EXPECTED = {
    "CoreVCNativeOrdered": ("acyclic", "permutation"),
    ROOT: ("Certified.read", "ordered", "names", "distinct", "position", "reused",
           "ledger", "recursive", "loops"),
    ROOT+"Example": ("Example.inventory", "Example.swapped", "Example.duplicated",
                    "Example.changedBase")
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def distance_proof():
    # Reuse the entire mathematical result, supplying its call-table premise
    # from the native release. There is no import of the statement proofs.
    original = (direct.HERE / "CoreVCCallExample.lean").read_text()
    head = "import CoreVCCallStatements\n"
    require(original.startswith(head), "review the example proof imports")
    return """import CoreVCNativeInventoryExample

namespace Makoto.S1.CoreVC.Calls.Distance
open Bridge Windows Sample
theorem checked : ∀ q, CoreBytes.Projected raw Schema.decode q → Checked q ranks 32 :=
  Native.Example.checked
end Makoto.S1.CoreVC.Calls.Distance
open Makoto.S1.CoreVC.Calls.Sample
""" + original.removeprefix(head) + """
run_cmd checkNativeProofAxioms `Makoto.S1.CoreVC.Calls.Distance.exact_distance
"""


def check(folder, prior, distance=False):
    # Only consume the generated observation from an already checked local
    # invocation of corevc_native.py. Never import binaries from a download.
    if prior:
        for pattern in ("CoreVCNativeKernel", "CoreVCNativeObserved",
                        "CoreVCNativeInputs[0-9]*", "CoreVCNativeGoal[0-9]*", "CoreVCNativeExample"):
            for p in prior.glob(pattern+".lean"):
                shutil.copyfile(p, folder/p.name)
    root = ROOT+"Example" if prior else ROOT
    roots = [root, "CoreVCNativeOrdered"]
    if distance:
        require(prior and (prior / "main.mkt").read_bytes() == direct.core_vc_calls.SOURCE.read_bytes(),
                "expected the checked Distance release")
        (folder / "CoreVCNativeDistance.lean").write_text(distance_proof())
        roots.append("CoreVCNativeDistance")
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="1")
    reports, sources, reused = {}, {}, []
    for name, rel in direct.modules(folder, roots):
        obj = rel.removesuffix(".lean")+".olean"
        raw = (folder/rel).read_bytes()
        sources[rel] = sha256(raw).hexdigest()
        if prior and name not in roots and name not in EXPECTED and (prior/obj).is_file():
            require((prior/rel).read_bytes() == raw, "unmatched cache source "+name)
            shutil.copyfile(prior/obj, folder/obj)
            reused.append(name)
            continue
        print("Checking", name, flush=True)
        output = ""
        for cmd in (["lean", "-j1", "-s", "131072", "-DwarningAsError=true", "-o", obj, rel],
                    ["leanchecker", name]):
            p = subprocess.run(cmd, env=env, cwd=folder, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
            require(p.returncode == 0, "failed "+name+"\n"+p.stdout[-1800:])
            output += p.stdout
        if name == "CoreVCNativeDistance":
            output_line = ("'Makoto.S1.CoreVC.Calls.Distance.exact_distance' depends on axioms: "
                           "[propext, Classical.choice, Quot.sound]")
            require(output.splitlines() == [output_line], "unexpected distance proof report")
            reports[name] = [output_line]
        elif name in EXPECTED:
            reports[name] = output.splitlines()
            expected = [f"'Makoto.S1.CoreVC.Native.{item}' depends on axioms: "
                        "[propext, Classical.choice, Quot.sound]" for item in EXPECTED[name]]
            require(reports[name] == expected, "unexpected assumptions in "+name+"\n"+output)
    expected_keys = set(EXPECTED) if prior else {ROOT, "CoreVCNativeOrdered"}
    if distance:
        expected_keys.add("CoreVCNativeDistance")
    require(set(reports) == expected_keys, "missing proof reports")
    return {"reports": reports, "reused": reused, "sources": sources}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checked", type=Path, help="trusted local corevc_native.py output, enables controls")
    p.add_argument("--distance", action="store_true", help="derive exact distance from eight native receipts")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    version = (direct.core_vc.check.LEAN/"lean-toolchain").read_text().strip().split(":v")[-1]
    require(subprocess.check_output(["lean", "--version"], text=True).startswith(
        f"Lean (version {version},"), "wrong Lean version")
    with TemporaryDirectory(prefix="inventory-s1-") as tmp:
        info = check(Path(tmp).resolve(), args.checked.resolve(strict=True) if args.checked else None, args.distance)
    count = sum(map(len, info["reports"].values()))
    print("Checked", count, "conclusions with", len(info["reused"]), "trusted local imports.")
    if args.report:
        with args.report.open("x") as f:
            json.dump(info, f, indent=2, sort_keys=True)
            f.write("\n")


if __name__ == "__main__":
    main()
