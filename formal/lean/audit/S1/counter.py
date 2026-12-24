"""Replay the mixed-counter S1 execution theorem and the separate production matrix checks."""
import argparse
import json
from pathlib import Path

import aggregate
import counter_inputs as cases

machine, scalar = aggregate.machine, aggregate.scalar
digest, check, within = aggregate.digest, aggregate.check, aggregate.within
MODULES = ["Counter" + n for n in "Heap Code Total Graph Read Window All Evidence Packet".split()]
ROOT = ["CounterPacket"]
C = aggregate.S1 + "Counter."
TARGETS = within(C, """
Updated.valid Updated.stable Updated.actual Updated.unique Updated.next Present.writes linked
send assign dispatchGoal stepGoal keeps fragments advance body countGoal goals sound
sameTypes_iff sameGraph_iff borrowers entryPoint Read.decoded escaped once restore unroll roll
present bridge outcome checked execution Evidence.replayed Evidence.every Packet.sound
""")
PIN = "68c1c5c0d4b28c89302ecb300ebf82f1a8e9d282d759f979f2b5a6af3e7de406"
VM = "CounterVM.lean"
EXPECTED = [
    "combined 24 receipts, 31 branches, 18 Core edits, 72 row edits",
    "nested 27 receipts, 34 branches, 20 Core edits, 81 row edits",
    "release 29 receipts, 37 branches, 21 Core edits, 87 row edits",
]


def walk():
    def vector(xs):
        return "#[" + ",".join(chr(96) + name for name in xs) + "]"

    step = within(C, "Updated.actual Updated.next linked bridge")
    graph = within(aggregate.B, "Sequence.simulate Sequence.Demo.output Sequence.Demo.covered")
    loops = within(C, "goals stepGoal countGoal advance fragments body")
    reading = within(C, "Read.decoded Read.fragment Read.stepType Read.countType borrowers")
    core = within(C, "execution checked unroll roll outcome") + step + graph + loops + reading
    evidence = within(C, "Evidence.replayed Evidence.every Evidence.one") + [
        aggregate.B + "Sequence.Certificates.kernel", "NativeProof.DirectAffineGoal.accepted_refutes"]
    rows = [
        (C + "bridge", step[2:] + graph, evidence),
        (C + "sound", loops + [aggregate.S1 + "sound", aggregate.S1 + "Observation.progress"], evidence),
        (C + "execution", core, evidence),
        (C + "Evidence.every", evidence, loops),
        (C + "Packet.sound", core + evidence, [aggregate.A + "ledger"]),
    ]
    specs = ",\n    ".join(f"({chr(96)}{key}, {vector(need)}, {vector(skip)})"
                            for key, need, skip in rows)
    head, body = aggregate.walk().split("  for (root,need,skip) in #[", 1)
    return head.replace("import AggregateBoundary\nimport AggregateRaw", "import CounterPacket") + (
        "  for (root,need,skip) in #[" + specs + "] do\n" + body.split("] do\n", 1)[1])


def projection(args):
    parents, original, _, _, _, info = aggregate.projection(args)
    raw = (args.aggregates / "report.json").read_bytes()
    check(digest(raw) == aggregate.PIN and json.loads(raw)["inputs"] == info, "wrong aggregate proof")
    pool = parents | original
    new = {key: (machine.HERE / (key + ".lean")).read_text() for key in MODULES}
    used = machine.closure(pool | new, ROOT)
    check(not pool.keys() & new.keys() and new.keys() <= used.keys(), "wrong counter proof closure")
    before = {k: v for k, v in used.items() if k in pool}
    audit = scalar.verified.theorem_audit(sorted(new), TARGETS, ROOT)
    scan = walk()
    vm = (machine.HERE / VM).read_text()
    captures, hashes = cases.captures(args.dispatch, args.recognized)
    scripts = dict(audit=audit, scan=scan, vm=vm, reader=(machine.HERE / "counter_inputs.py").read_text())
    inputs = dict(aggregate=aggregate.PIN, imports=machine.digests(before), proof=machine.digests(new),
                  scripts=machine.digests(scripts), cases=hashes)
    return before, new, audit, scan, vm, captures, inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    roots = ("bundle", "parent", "loans", "boxes", "agreement", "integrated", "dispatch",
             "recognized", "aggregates")
    for name in roots:
        parser.add_argument("--" + name, type=Path, required=True)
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
    before, new, audit, scan, vm, captures, info = projection(args)
    print(len(before), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        check(not args.checked, "archive comparison does not use Lean inputs")
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "wrong counter report")
        data = json.loads(raw)
        check(data["inputs"] == info and set(data["replay"]) == set(new) and
              data["controls"] == EXPECTED, "changed inputs or coverage")
        print("Matched three mixed releases and 80 observed receipts. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], before)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, before, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    assumptions = machine.execute(tree, ["--stdin"], audit)
    dependencies = machine.execute(tree, ["--stdin"], scan)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing assumption audit")
    check(len(dependencies) == 5 and all(s.startswith("Verified ") for s in dependencies),
          "wrong dependency checks")
    print(*assumptions, *dependencies, sep="\n", flush=True)
    (tree / VM).write_text(vm)
    cases.write(tree / "controls", captures)
    prelude = args.bundle / "mixed/Count/Prelude.lean"
    controls = machine.execute(tree, ["--run", VM, str(prelude), str(tree / "controls"),
                                      *(str(args.dispatch / root) for root in cases.PACKAGES)])
    print(*controls, sep="\n", flush=True)
    check(controls == EXPECTED, "unexpected coverage")
    check(projection(args)[-1] == info, "input changed during replay")
    raw = scalar.canonical(dict(inputs=info, replay=logs, assumptions=assumptions,
                                dependencies=dependencies, controls=controls))
    (tree / "report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == PIN, "different counter report")


if __name__ == "__main__":
    main()
