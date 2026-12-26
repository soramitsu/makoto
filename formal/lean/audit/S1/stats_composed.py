"""Kernel replay of composed data packages with ordinary and constructor rows.

Use a fresh --work directory and a checked package proof tree for --checked.
The fixture contains two ordinary bodies and one checked constructor. This
does not extend the ordinary symbolic fragment or the production verifier.
"""

import argparse
import json
from pathlib import Path
import subprocess

import data_package as package
import stats_constructor as constructors

HERE = Path(__file__).resolve().parent
REAL = constructors.real
MACHINE = constructors.MACHINE
NEW = ("StatsConstructorBridge", "StatsConstructorStack", "StatsConstructorPackage",
       "StatsConstructorPackageCases")
BRIDGE = ("resultPromise", "exactPromise", "logic")
COMPOSED = ("ordinary", "constructorRule", "stack", "safe", "returns", "total", "package",
            "ordinaryTable", "atFunction", "constructorProof", "covered", "exactReturns", "correct",
            "Cases.joint", "Cases.canonical", "Cases.labelsRequired", "Cases.claimsRequired",
            "Cases.rowsRequired", "Cases.remainsOpen")


def replay(args):
    tree = args.work.resolve() / "proof"
    tree.mkdir(parents=True)
    version = (REAL.ROOT / "formal/lean/lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    REAL.require(subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"),
                 f"expected Lean {version}")
    modules = {n: (REAL.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in constructors.BASE}
    modules.update({n: (constructors.HERE / (n + ".lean")).read_text(encoding="utf-8")
                    for n in constructors.PROOFS if n != "StatsConstructorCases"})
    modules.update({n: (HERE / (n + ".lean")).read_text(encoding="utf-8") for n in NEW})
    deps = [d for src in modules.values() for d in MACHINE.scalar.imports(src) if d not in modules]
    prior = MACHINE.closure(package.sources(), deps)
    MACHINE.load_dependencies(tree, [args.checked.resolve()], prior)
    MACHINE.replay(tree, modules, 2)
    targets = ["Makoto.S1.Raw.Full.StatsConstructor." + t for t in BRIDGE]
    targets.extend("Makoto.S1.Raw.Full.Goal.Package.Composed." + t for t in COMPOSED)
    audit = MACHINE.scalar.verified.theorem_audit(list(modules), targets, [NEW[-1]])
    result = MACHINE.execute(tree, ["--stdin"], audit)
    REAL.require(len(result) == 1 and result[0].startswith("Audited "), "assumption audit")
    report = dict(audit=result[0], conclusions=targets,
                  modules={n: REAL.sha(src.encode()) for n, src in sorted(modules.items())})
    (args.work / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(result[0], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--checked", required=True, type=Path)
    replay(parser.parse_args())
