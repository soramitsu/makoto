"""Combine Gate host proofs with regenerated scalar bodies and examples."""
import argparse
import json
from pathlib import Path

import data_call
import data_cert as cert
import data_package
import gate_entry
import real_goals as real
import stats_constructor as fixtures

MODULES = ("DataScalarReplay", "GateBundle")


def replay(tree, entry, checked):
    machine = cert.machine
    modules = {n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in MODULES}
    deps = {**data_package.sources(), **gate_entry.sources()}
    imported = [dep for src in modules.values() for dep in machine.scalar.imports(src) if dep not in modules]
    prior = machine.closure(deps, imported)
    machine.load_dependencies(tree, [entry.resolve(), checked.resolve()], prior)
    machine.replay(tree, modules, 2)
    print(*machine.execute(tree, ["--stdin"], data_call.audit(modules)), sep="\n")
    machine.replay(tree, {"StatsConstructorPrinter": fixtures.printer()}, 1)


def compare(path, expected, measured):
    name = expected["name"]
    raw = path.read_bytes()
    p = json.loads(raw, object_pairs_hook=real.unique)
    real.require(p["package"] == name == measured["name"] and
                 p["entry"] == expected["entry"] == measured["entry"] and
                 expected["core"] == cert.identity.tagged("core", raw), f"{name}: Core identity")
    inventory = [{"id": i, "name": f["name"]["module"] + "::" + f["name"]["name"]}
                 for i, f in enumerate(p["fns"]) if f["body"] is not None]
    rows = measured["bodies"]
    real.require(inventory == expected["bodies"] == [dict(id=r["id"], name=r["name"]) for r in rows],
                 f"{name}: body inventory")
    wanted = {r["name"]: [] for r in rows}
    real.require(len(wanted) == len(rows), f"{name}: duplicate body")
    for goal in expected["goals"]:
        if goal["kind"] == "function":
            wanted[goal["item"]].append(goal)
    matched = []
    accepted = []
    for row in rows:
        fn = row["name"]
        if row["goals"] is None:
            continue
        refs = wanted[fn]
        real.require(row["goals"] == [g["text"] for g in refs] and
                     all(fn + g["text"].split()[0] == g["id"] for g in refs),
                     f"{name}: different scalar questions in {fn}")
        accepted.append(fn)
        matched.extend(g["id"] for g in refs)
    real.require(len(set(matched)) == len(matched), f"{name}: duplicate question")
    return dict(name=name, bodies=len(rows), accepted=accepted, matched=matched)


def corpus(args, tree):
    paths = {}
    archive = fixtures.archive_info(args.archive)
    build = None
    for suite, folder in (("windows-release", args.inputs), ("archive", args.archive)):
        for name in real.SUITES[suite]:
            path = (folder / (name + ".json")).resolve()
            expected = real.read(path.with_suffix(".ukehi"))
            real.require(name == expected["name"] and path not in paths, f"wrong or repeated {path}")
            if suite == "archive":
                real.require(archive["packages"][name]["core"] == expected["core"], f"{name}: archive")
            else:
                doc = json.loads(real.released_bytes(name, args), object_pairs_hook=real.unique)
                real.release(name, expected, doc)
                identity = (doc["codegen"]["target"], doc["toolchain"]["build"])
                real.require(build is None or identity == build, "mixed builds")
                build = identity
            paths[path] = suite, expected
    lines = cert.machine.execute(tree, ["--run", real.HERE / "DataScalarCorpus.lean", *paths])
    reports = []
    for (path, (suite, expected)), line in zip(paths.items(), lines, strict=True):
        report = compare(path, expected, json.loads(line, object_pairs_hook=real.unique))
        if report["name"] == "gate":
            real.require(report["accepted"] == ["main::nothing_to_test_without_the_host", "selection::accepts"]
                         and report["matched"] == ["main::nothing_to_test_without_the_host#s0.assert.1",
                                                  "selection::accepts#s1.postcondition.1"], "Gate scalar rows")
        reports.append(dict(report, suite=suite))
    for name in ("windows-release", "archive"):
        group = [r for r in reports if r["suite"] == name]
        print(name, sum(r["bodies"] for r in group), "bodies,", sum(len(r["accepted"]) for r in group),
              "closed by scalar replay,", sum(len(r["matched"]) for r in group), "questions")
    (tree.parent / "report.json").write_text(json.dumps(reports, indent=2) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("work", "inputs", "archive", "reviewed", "provider", "entry", "checked"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir()
    tree = work / "proof"
    tree.mkdir()
    replay(tree, args.entry, args.checked)
    corpus(args, tree)
    result = cert.machine.execute(tree, ["--run", real.HERE / "GateBundleProbe.lean",
                                         (args.inputs / "gate.json").resolve()])
    real.require(result == ["gate: 4 bodies, 2 examples, 2 false goals and 10 bundle refusals OK"],
                 f"unexpected bundle result {result!r}")
    print(*result, sep="\n")


if __name__ == "__main__":
    main()
