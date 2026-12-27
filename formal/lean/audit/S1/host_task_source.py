"""Replay two package calls and complete finite scheduling prefixes."""

import argparse
import json
from pathlib import Path

import data_cert as cert
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOT = "HostTaskCompletion"
TARGETS = (
    "certify", "safe", "total", "single", "bounded", "scheduled", "fromBytes",
    "actions", "encode", "selected", "finishPath", "completePrefix", "fundedPair", "gate",
)


def check(args):
    proof = args.proof.resolve()
    sample = (proof / "contractbox.json").read_bytes()
    gate = (args.inputs / "gate.json").resolve()
    observed = real.read(gate.with_suffix(".ukehi"))
    release = real.released_bytes("gate", args)
    real.release("gate", observed, json.loads(release, object_pairs_hook=real.unique))
    real.require(observed["core"] == cert.identity.tagged("core", gate.read_bytes()), "different Gate Core")
    tree = args.work.resolve()
    tree.mkdir()
    all_sources = host_reserve.sources(ROOT)
    prior = machine.closure(all_sources, ["HostHeapDepthPackage", "HostHeapKeepPackage"])
    machine.load_dependencies(tree, [proof], prior)
    added = {name: src for name, src in all_sources.items() if name not in prior}
    machine.replay(tree, added, args.jobs)
    names = ["Makoto.S1.HostReserve.VC.Scheduled.Pair.Source." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(added), names, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for probe, name, data, expected in (
        ("HostTaskSourceProbe", "post", sample,
         "Scheduled allocation, 120 runs, both spawn answers, independent grants, 3 task orders, 5 fuel pairs"),
        ("HostTaskProbe", "gate", gate.read_bytes(),
         "gate: 50 exact limits, 36 schedules, 6 blocked or invalid transitions refused"),
    ):
        core = tree / (name + ".json")
        core.write_bytes(data)
        result = machine.execute(tree, ["--run", real.HERE / (probe + ".lean"), core])
        real.require(result == [expected] and core.read_bytes() == data, f"unexpected {name} result {result!r}")
        print(*result, sep="\n")
    real.require((proof / "contractbox.json").read_bytes() == sample, "changed allocation input")
    real.require(real.released_bytes("gate", args) == release and
                 cert.identity.tagged("core", (tree / "gate.json").read_bytes()) == observed["core"],
                 "changed Gate release")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new disposable proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--inputs", type=Path, required=True, help="Windows comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--proof", type=Path, required=True, help="trusted host_heap_bounds.py output")
    check(parser.parse_args())
