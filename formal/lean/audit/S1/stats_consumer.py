"""Replay checked consumers of the ordered-pair constructor.

Use a fresh --work path and the proof directory from data_package.py for
--checked. Optional --constructor-run reads the saved stats_constructor.py
comparison for windows-release and archive. It observes prefix and body
coverage separately. This comparison relies on the saved Core inventory.
"""
import argparse
import json
from pathlib import Path
import subprocess

import data_package as package
import stats_composed as composed
import stats_constructor as constructors

HERE = Path(__file__).resolve().parent
REAL = constructors.real
MACHINE = constructors.MACHINE
CHECK = REAL.require
NEW = ("StatsConsumerBind", "StatsConsumerRead", "StatsConsumerGoal", "StatsConsumerPackage",
       "StatsConsumerCases")
TARGETS = ("checked", "moved", "binding", "Read.produced", "Read.represented", "shape",
           "current", "readStep", "sound", "existingTable", "generated", "covered",
           "exactReturns", "correct", "Cases.joint", "Cases.results", "Cases.receipts",
           "Cases.inventory", "Cases.changes")


def replay(tree, checked):
    version = (REAL.ROOT / "formal/lean/lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    CHECK(subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"),
          f"expected Lean {version}")
    modules = {n: (REAL.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in constructors.BASE}
    modules.update({n: (constructors.HERE / (n + ".lean")).read_text(encoding="utf-8")
                    for n in constructors.PROOFS if n != "StatsConstructorCases"})
    modules.update({n: (composed.HERE / (n + ".lean")).read_text(encoding="utf-8")
                    for n in composed.NEW if n != "StatsConstructorPackageCases"})
    modules.update({n: (HERE / (n + ".lean")).read_text(encoding="utf-8") for n in NEW})
    modules["StatsConstructorPrinter"] = constructors.printer()
    proof_modules = list(modules)
    modules["StatsConsumerObserve"] = (HERE / "StatsConsumerObserve.lean").read_text(encoding="utf-8")
    deps = [d for src in modules.values() for d in MACHINE.scalar.imports(src) if d not in modules]
    prior = MACHINE.closure(package.sources(), deps)
    MACHINE.load_dependencies(tree, [checked.resolve()], prior)
    MACHINE.replay(tree, modules, 2)
    targets = ["Makoto.S1.Raw.Full.Goal.Package.Consumer." + t for t in TARGETS] + ["statsCanonical"]
    audit = MACHINE.scalar.verified.theorem_audit(proof_modules, targets, [NEW[-1], "StatsConstructorPrinter"])
    result = MACHINE.execute(tree, ["--stdin"], audit)
    CHECK(len(result) == 1 and result[0].startswith("Audited "), "assumption audit")
    print(result[0], flush=True)
    return dict(audit=result[0], conclusions=targets,
                modules={n: REAL.sha(src.encode()) for n, src in sorted(modules.items())})


def compare(tree, saved):
    rows = REAL.read(saved / "report.json")["packages"]
    expected = {("input", n) for n in REAL.SUITES["windows-release"]}
    expected.update(("archive", n) for n in REAL.SUITES["archive"])
    CHECK(len(rows) == len(expected) and {(r["group"], r["name"]) for r in rows} == expected,
          "expected the Windows release inventory and pinned archive")
    inputs = tree.parent / "inputs"
    inputs.mkdir()
    inventory = {}
    for row in rows:
        filename = f'{row["group"]}-{row["name"]}.json'
        raw = (saved / "inputs" / filename).read_bytes()
        CHECK(row["core"] == "sha256:" + REAL.sha(b"makoto.core.v1\0" + raw), "different Core " + filename)
        path = inputs / filename
        path.write_bytes(raw)
        inventory[path] = row
    controls = constructors.controls(inputs, (inputs / "input-echo.json").read_bytes())
    paths = [*inventory, *controls]
    lines = MACHINE.execute(tree, ["--run", "StatsConsumerObserve.lean", *paths])
    observations = {}
    counts = {"input": 0, "archive": 0}
    for path, line in zip(paths, lines, strict=True):
        actual = json.loads(line, object_pairs_hook=REAL.unique)
        doc = REAL.read(path)
        bodies = [(i, f["name"]["module"] + "::" + f["name"]["name"])
                  for i, f in enumerate(doc["fns"]) if f["body"] is not None]
        CHECK(actual["name"] == doc["package"] and bodies == [(f["id"], f["name"]) for f in actual["bodies"]],
              "body inventory " + path.name)
        found = [f for f in actual["bodies"] if "callee" in f]
        if path in inventory:
            row = inventory[path]
            CHECK(actual["name"] == row["name"] and len(bodies) == row["bodies"], "wrong package " + path.name)
            counts[row["group"]] += len(bodies)
        label = controls.get(path)
        if path.name == "input-echo.json" or label in ("order", "post"):
            CHECK(found == [dict(id=18, name="echo::records_keep_sent_below_received", callee=15,
                                 call=0, bind=1, remaining=9, valid=label is None, read=False, generated=False)],
                  "unexpected Echo prefix " + path.name)
        else:
            CHECK(not found, "unexpected consumer " + path.name)
        observations[path.name] = found
    print("Checked", counts["input"], "Windows and", counts["archive"], "archive bodies and",
          len(controls), "Echo controls. One valid prefix. No complete consumer bodies.")
    return dict(counts=counts, prefixes=observations)


def main(args):
    tree = args.work.resolve() / "proof"
    tree.mkdir(parents=True)
    report = replay(tree, args.checked)
    if args.constructor_run:
        report["comparison"] = compare(tree, args.constructor_run)
    (args.work / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--checked", required=True, type=Path)
    parser.add_argument("--constructor-run", type=Path)
    main(parser.parse_args())
