"""Replay one disjoint S1 package checker over the earlier 37-package census."""
import argparse
import json
from collections import Counter
from pathlib import Path

import counter_goals as goals
import counter_matrix_check as matrices

aggregate = goals.prior.aggregate
check, digest = goals.check, goals.digest
machine, scalar = goals.machine, goals.scalar
U = aggregate.NATIVE + "Unified."
NAME = "Unified"
VM = "UnifiedVM.lean"
PIN = "924956b27c2b571305b8bf8faf5f5211c0412faf8390ab704a0cd6a9dcd207dd"
AUDIT = scalar.verified.theorem_audit([NAME], goals.within(U, "selects excluded exactUnion sound excludes"),
                                      [NAME])


def walk():
    def vector(names):
        return "#[" + ",".join(chr(96) + name for name in names) + "]"

    earlier = goals.within(aggregate.NATIVE, "Extended.sound Combined.General.declarations OpenCore.sound")
    mixed = goals.within(goals.prior.C, "Matrices.Packet.sound Matrices.Source.checked Goals.sound "
                                       "Goals.read Goals.countGoals Evidence.replayed execution")
    rows = [
        (U + "excluded", earlier + [aggregate.E + "unsupported", goals.prior.C + "execution"],
         [goals.prior.C + "Matrices.Packet.sound"]),
        (U + "exactUnion", earlier + mixed + [U + "excluded", U + "selects"], []),
        (U + "sound", earlier + mixed + [aggregate.A + "prefixes", aggregate.A + "ledger"], []),
    ]
    specs = ",\n    ".join(f"({chr(96)}{key}, {vector(need)}, {vector(skip)})"
                            for key, need, skip in rows)
    head, body = goals.walk().split("  for (root,need,skip) in #[", 1)
    return head.replace("import CounterGoalPacket", "import Unified") + (
        "  for (root,need,skip) in #[" + specs + "] do\n" + body.split("] do\n", 1)[1])


def pinned(path, expected):
    raw = (path / "report.json").read_bytes()
    check(digest(raw) == expected, f"changed parent {path}")
    return json.loads(raw)


def projection(args):
    earlier, additions, _, _, _, previous = aggregate.projection(args)
    check(pinned(args.aggregates, aggregate.PIN)["inputs"] == previous, "wrong earlier checker")
    before, new, _, captures, info = goals.projection(args)
    report = pinned(args.goals, goals.PIN)
    _, src, _, reconstructed = goals.compare(args, args.goals / "generated", captures)
    goals.validate(report, info, reconstructed)
    check((args.goals / "CounterOriginal.lean").read_bytes() == src.encode(), "wrong raw proof")
    raw = pinned(args.matrices, matrices.PIN)["inputs"]
    sources = matrices.sources()
    check(raw["goals"] == goals.PIN and raw["sources"] == {k: digest(v) for k, v in sources.items()},
          "matrix source mismatch")
    mixed = {key: sources[key + ".lean"].decode() for key in matrices.MODULES}
    pool = earlier | additions
    for name, text in (before | new).items():
        check(pool.setdefault(name, text) == text, "conflicting module " + name)
    proof = mixed | {NAME: (machine.HERE / "Unified.lean").read_text()}
    used = machine.closure(pool | proof, [NAME])
    check(not pool.keys() & proof.keys() and proof.keys() <= used.keys(), "wrong theorem closure")
    parents = {k: v for k, v in used.items() if k in pool}
    vm = (machine.HERE / VM).read_text()
    data = previous["packages"]
    check(len({v["core"] for v in data.values()}) == len({v["ofuda"] for v in data.values()}) == 37,
          "expected distinct packages")
    check(len({b for v in data.values() for b in v["payloads"].values()}) == 245, "payload count")
    scripts = machine.digests(dict(vm=vm, audit=AUDIT, dependencies=walk(), matrixAudit=matrices.AUDIT))
    inputs = dict(prior=[aggregate.PIN, goals.PIN, matrices.PIN], imports=machine.digests(parents),
                  proof=machine.digests(proof), scripts=scripts, packages=data)
    return parents, proof, vm, inputs


def summarize(data, inputs):
    check(data["inputs"] == inputs and set(data["replay"]) == set(inputs["proof"]), "input mismatch")
    check(len(data["assumptions"]) == 2 and all(s.startswith("Audited ") for s in data["assumptions"]),
          "assumption audit missing")
    check(len(data["dependencies"]) == 3 and all(s.startswith("Verified ") for s in data["dependencies"]),
          "transitive dependency audit missing")
    expected, routes = {}, []
    for name, item in inputs["packages"].items():
        route = item["route"] if item["accepted"] else "mixed"
        routes.append(route)
        expected[name] = f"{route} {item['receipts']} {item['functions']} 4 rejected edits"
    check(data["verdicts"] == expected and Counter(routes) ==
          {"scalar": 12, "ownership": 17, "aggregate": 5, "mixed": 3}, "unexpected census")
    print("Matched 37 packages, 114 declarations, 273 receipts, 245 payloads and 148 edits.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    roots = ("bundle", "parent", "loans", "boxes", "agreement", "integrated", "dispatch",
             "recognized", "aggregates", "counters", "goals")
    for name in roots:
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--matrices", type=Path, help="defaults to the sibling core-matrices archive")
    parser.add_argument("--checked", action="append", type=Path, default=[],
                        help="trust earlier objects after comparing regenerated parent sources")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    args = parser.parse_args()
    for name in roots:
        setattr(args, name, getattr(args, name).resolve())
    args.releases = args.integrated / "releases"
    args.matrices = args.matrices or args.goals.parent / "core-matrices"
    parents, proof, vm, inputs = projection(args)
    print(len(parents), "parents and", len(proof), "replayed modules.", flush=True)
    if args.archive:
        check(not args.checked, "archive comparison needs no objects")
        summarize(pinned(args.archive, PIN), inputs)
        print("Archive comparison only. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], parents)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, parents, args.jobs)
    logs = machine.replay(tree, proof, args.jobs)
    assumptions = machine.execute(tree, ["--stdin"], AUDIT) + machine.execute(tree, ["--stdin"], matrices.AUDIT)
    dependencies = machine.execute(tree, ["--stdin"], walk())
    print(*assumptions, *dependencies, sep="\n", flush=True)
    (tree / VM).write_text(vm)
    folders = aggregate.folders(args)
    prelude = args.bundle / "mixed/Count/Prelude.lean"
    observations = machine.execute(tree, ["--run", VM, str(prelude), *map(str, folders.values())])
    verdicts = dict(zip(folders, observations, strict=True))
    data = dict(inputs=inputs, replay=logs, assumptions=assumptions,
                dependencies=dependencies, verdicts=verdicts)
    summarize(data, inputs)
    check(projection(args)[-1] == inputs, "changed inputs during replay")
    raw = scalar.canonical(data)
    (tree / "report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == PIN, "different unified report")


if __name__ == "__main__":
    main()
