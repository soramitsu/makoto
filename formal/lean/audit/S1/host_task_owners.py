"""Check shared-reference counts across scheduled host and heap calls."""

import argparse
import json
from pathlib import Path

import data_cert as cert
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOT = "HostTaskOwnersProbe"
TARGETS = (
    "Owners.projected", "Owners.completed", "Owners.ordinary", "Owners.transfers",
    "Owners.checked", "Owners.schedules", "Owners.finishes", "Owners.prepared", "Owners.source",
    "Pair.Owners.holds", "Pair.Owners.pair", "Pair.Owners.scheduled", "Pair.Owners.countsOfAligned",
)
POST = "sha256:2d1b96a0a376af46524d98152a0c6e6a689d0f947cb66a84f870680d035ee5d8"
EXPECTED = "Scheduled references, 76 runs, 948 live pools, 6 references, 3 distinct, 7 controls"


def inputs(args):
    post = (args.calls / "post.json").read_bytes()
    gate = (args.calls / "gate.json").read_bytes()
    transcript = (args.inputs / "gate.ukehi").read_bytes()
    release = real.released_bytes("gate", args)
    observed = json.loads(transcript, object_pairs_hook=real.unique)
    real.release("gate", observed, json.loads(release, object_pairs_hook=real.unique))
    real.require(gate == (args.inputs / "gate.json").read_bytes() and
                 observed["core"] == cert.identity.tagged("core", gate), "different Gate Core")
    real.require(cert.identity.tagged("core", post) == POST, "different allocation fixture")
    return post, gate, transcript, release


def check(args):
    snapshot = inputs(args)
    tree = args.work.resolve()
    tree.mkdir()
    sources = host_reserve.sources(ROOT)
    prior = machine.closure(sources, ["HostTaskSource", "SharedHeapReachable"])
    machine.load_dependencies(tree, [args.calls.resolve(), args.shared.resolve()], prior)
    added = {name: text for name, text in sources.items() if name not in prior}
    machine.replay(tree, added, args.jobs)
    targets = ["Makoto.S1.HostReserve.VC.Scheduled." + name for name in TARGETS]
    audit = machine.scalar.verified.theorem_audit(list(added), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    post, gate = tree / "post.json", tree / "gate.json"
    post.write_bytes(snapshot[0])
    gate.write_bytes(snapshot[1])
    probe = tree / (ROOT + ".lean")
    real.require(probe.read_text(encoding="utf-8") == sources[ROOT], "changed scheduler probe")
    output = machine.execute(tree, ["--run", probe, post, gate])
    real.require(output == [EXPECTED], f"unexpected scheduler results {output!r}")
    real.require((post.read_bytes(), gate.read_bytes()) == snapshot[:2] and inputs(args) == snapshot,
                 "changed scheduler inputs")
    real.require(host_reserve.sources(ROOT) == sources and
                 probe.read_text(encoding="utf-8") == sources[ROOT], "changed scheduler sources")
    print(*output, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new disposable proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--calls", type=Path, required=True, help="trusted host_task_source.py output")
    parser.add_argument("--shared", type=Path, required=True, help="trusted shared_heap.py output")
    parser.add_argument("--inputs", type=Path, required=True, help="Windows comparison inputs")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Windows archives")
    check(parser.parse_args())
