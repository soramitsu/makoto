"""Check subsets of the reviewed Windows releases in the original call machine."""

import argparse
import json
from pathlib import Path

import data_package
import real_goals as real

machine = data_package.cert.machine
MODULES = (
    "DataCallExtend",
    "DataGoalExtend",
    "DataSpecExtend",
    "DataSubsetCheck",
    "DataSubsetProof",
    "DataSubsetScalar",
    "DataSubsetCert",
)
COVER_MODULES = (
    "DataSubsetFault",
    "DataSubsetSafety",
    "DataSubsetRows",
    "DataSubsetOctet",
)
PROBES = ("DataSubsetProbe", "DataSubsetBudgetProbe")
COVER_RESULT = (
    "Windows body covers: 799 exact limits, 161 returns, 7 cover edits, 5 row edits, 1 mayDiverge control"
)
SCALAR = {"gate": 2, "files": 1, "tls": 13}
SELECTED = {
    "gate": [7, 8],
    "files": [5],
    "echo": [6, 11, 12, 17, 19, 20],
    "crypto": [],
    "tls": [5],
}
ROOT = "Makoto.S1.Raw.Full."
TARGETS = (
    "Calls.Extend.enter",
    "Goal.Obligation.withTypes",
    "Goal.mean.withLayout",
    "Goal.Subset.extension",
    "Goal.Subset.same",
    "Goal.Subset.settled",
    "Goal.Subset.correct",
    "Goal.Subset.fromBytes",
    "Goal.Subset.modeled",
    "Goal.Subset.discharge",
    "Goal.Subset.certified",
    "Goal.Subset.Scalar.valid",
    "Goal.Subset.Scalar.certified",
    "Calls.Extend.reachFault",
    "Calls.Extend.enterFault",
    "Goal.Subset.safe",
    "Goal.Subset.safetyFromBytes",
    "Goal.Subset.combine",
    "Goal.Subset.whole",
    "Goal.Subset.Scalar.covered",
    "Goal.Subset.verifiedRows",
    "Goal.Subset.filesCorrect",
    "Goal.Cert.Octet.replayed",
)


def inventory(name, args):
    path = args.inputs / (name + ".json")
    core = path.read_bytes()
    transcript = real.read(path.with_suffix(".ukehi"))
    packet = json.loads(real.released_bytes(name, args), object_pairs_hook=real.unique)
    real.release(name, transcript, packet)
    actual = real.read(Path(str(path) + ".lean-observation"))
    checked = real.compare(name, core, transcript, actual, True)
    real.require(not checked["refused"], f"{name}: incomplete Windows transcript")
    bodies = {row["id"]: row["name"] for row in transcript["bodies"]}
    return core, transcript, bodies, checked["matched_ids"]


def count(name, line, transcript, bodies):
    label, *numbers = line.split()
    kept, total, generated, laws, finite, refused, mutations, modeled, *slots = map(
        int, numbers
    )
    expected = SELECTED.get(name, list(bodies))
    real.require(
        label == name
        and slots == expected
        and len(slots) == kept == finite
        and total == len(bodies) == refused + kept
        and modeled == 1
        and 0 <= laws <= generated
        and mutations == 5 * SCALAR.get(name, 0)
        and (name not in SCALAR or (generated == SCALAR[name] and laws == 0)),
        f"{name}: unexpected subset",
    )
    chosen = [bodies[i] for i in slots]
    matches = [
        g["id"]
        for g in transcript["goals"]
        if g["item"] in chosen and g["kind"] == "function"
    ]
    real.require(
        len(matches) == generated - laws, f"{name}: unexpected obligation count"
    )
    return {
        "core": transcript["core"],
        "slots": slots,
        "functions": chosen,
        "released_ids": matches,
        "additional": laws,
        "bodies": total,
        "refused": refused,
        "scalar_certified": name in SCALAR,
        "mutations": mutations,
    }


def sources(names):
    return {n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in names}


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    modules = sources(MODULES + COVER_MODULES)
    probes = sources(PROBES)
    roots = ["DataSubsetOctet"]
    package = data_package.sources()
    parents = machine.closure({**package, **modules}, roots)
    machine.load_dependencies(
        tree,
        [args.checked.resolve()],
        {n: s for n, s in parents.items() if n not in modules},
    )
    machine.replay(tree, modules, 2)
    audit = machine.scalar.verified.theorem_audit(
        list(modules), [ROOT + t for t in TARGETS], roots
    )
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    data = {n: inventory(n, args) for n in real.SUITES["windows-release"]}
    paths = []
    for name, (core, *_) in data.items():
        path = tree / (name + ".json")
        path.write_bytes(core)
        paths.append(path)
    for name, source in probes.items():
        (tree / (name + ".lean")).write_text(source, encoding="utf-8")
    output = machine.execute(tree, ["--run", tree / "DataSubsetProbe.lean", *paths])
    inputs = [tree / (name + ".json") for name in ("octet", "gate", "codec")]
    observed = machine.execute(tree, ["--run", tree / "DataSubsetBudgetProbe.lean", *inputs])
    real.require(observed == [COVER_RESULT], f"unexpected cover controls {observed!r}")
    print(*observed, sep="\n")
    real.require(sources(modules) == modules and sources(probes) == probes, "changed subset sources")
    for name, source in probes.items():
        real.require(
            (tree / (name + ".lean")).read_text(encoding="utf-8") == source,
            "changed subset probe " + name,
        )
    result = {}
    for (name, record), path, line in zip(data.items(), paths, output, strict=True):
        core, transcript, bodies, matched = record
        real.require(
            core == path.read_bytes() and record == inventory(name, args),
            f"{name}: changed inputs",
        )
        row = result[name] = count(name, line, transcript, bodies)
        selected = set(row["released_ids"])
        real.require(
            row["released_ids"] == [key for key in matched if key in selected],
            f"{name}: mismatched obligation order",
        )
    (tree / "subsets.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    for name, row in result.items():
        status = (
            f"Scalar certificate accepted, {row['mutations']} mutations refused."
            if row["scalar_certified"]
            else "Validity remains a premise."
            if row["slots"]
            else "No selected bodies."
        )
        print(
            f"{name}: {len(row['slots'])}/{row['bodies']} bodies, {len(row['released_ids'])} release goals, "
            f"{row['additional']} additional laws. {status}"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument(
        "--checked",
        type=Path,
        required=True,
        help="trusted data_package.py proof directory",
    )
    parser.add_argument(
        "--inputs", type=Path, required=True, help="Windows real_goals.py inputs"
    )
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    check(parser.parse_args())
