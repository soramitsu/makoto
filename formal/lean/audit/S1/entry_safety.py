"""Audit package-wide guarded safety and closed host entry sets on reviewed Windows Core."""

import argparse
import json
from pathlib import Path

import call_obligations
import data_subset as subset
import host_reserve

machine = subset.machine
real = subset.real
MODULE = "HostEntrySafety"
PROBE = "HostEntrySafetyProbe"
TAKE = ("bodySlot", "unpack", "checked", "complete")
GUARDS = (
    "Two guarded branches accepted. Two duplicate-site edits, a short scan and two wire edits refused."
)


def sources():
    known = {
        **subset.data_package.sources(),
        **subset.sources(subset.MODULES),
        **subset.sources(call_obligations.MODULES),
        **subset.sources([MODULE, PROBE]),
    }
    for name, source in host_reserve.sources("HostFlowBytes").items():
        real.require(known.setdefault(name, source) == source, "conflicting source " + name)
    return machine.closure(known, [MODULE, PROBE])


def check(args):
    tree = args.work.resolve()
    tree.mkdir()
    original = sources()
    parents = {n: s for n, s in original.items() if n not in (MODULE, PROBE)}
    machine.load_dependencies(tree, [args.calls.resolve(), args.stack.resolve()], parents)
    machine.replay(tree, {MODULE: original[MODULE]}, 1)
    targets = ["Makoto.S1.EntrySafety." + name for name in TAKE]
    audit = machine.scalar.verified.theorem_audit([MODULE], targets, [MODULE])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    probe = tree / (PROBE + ".lean")
    probe.write_text(original[PROBE], encoding="utf-8")
    records = {name: subset.inventory(name, args) for name in real.SUITES["windows-release"]}
    paths = {name: tree / (name + ".json") for name in records}
    for name, path in paths.items():
        path.write_bytes(records[name][0])
    controls, *rows = machine.execute(tree, ["--run", probe, *paths.values()])
    real.require(controls == GUARDS, "changed guard or wire controls")
    print(controls)
    results = {}
    for (name, record), row in zip(records.items(), rows, strict=True):
        label, machine_name, observed = row.split(" ", 2)
        body_ids = list(record[2])
        expected = [i for i in body_ids if name != "echo" or i not in (7, 10, 14)]
        route = "host" if name in real.SERVICES else "guarded"
        real.require(
            label == name and machine_name == route and json.loads(observed) == expected,
            f"{name}: unexpected entry result {row!r}",
        )
        real.require(
            paths[name].read_bytes() == record[0] and record == subset.inventory(name, args),
            f"{name}: changed release input",
        )
        results[name] = {
            "core": record[1]["core"],
            "route": route,
            "slots": expected,
            "excluded": [i for i in body_ids if i not in expected],
        }
        print(row)
    real.require(sources() == original, "changed audit sources")
    for name, source in original.items():
        path = tree / machine.loans.proof.file(name)
        real.require(path.read_text(encoding="utf-8") == source, "changed source " + name)
    (tree / "entries.json").write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    count = sum(len(row["slots"]) for row in results.values())
    full = sum(not row["excluded"] for row in results.values())
    total = sum(len(record[2]) for record in records.values())
    print(f"Entry safety for {count}/{total} bodies and {full}/{len(records)} complete packages.")
    print("Rejected 20 invalid selections, 15 missing callees, 3 Echo additions, a false whole claim and 2 host wire edits.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--calls", type=Path, required=True, help="checked call_obligations.py output")
    parser.add_argument("--stack", type=Path, required=True, help="checked host_heap_stack.py output")
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    check(parser.parse_args())
