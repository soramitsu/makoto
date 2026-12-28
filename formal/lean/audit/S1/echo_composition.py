"""Replay task and worker proofs on the reviewed Windows Echo program."""

import argparse
from pathlib import Path

import data_subset
import echo_boundaries
import echo_program as echo
import real_goals as real
import released_claims as released

machine = echo.machine
ROOTS = [
    "EchoTerminalCheck",
    "HostSpawnProgress",
    "EchoSpawnFrames",
    "HostEchoEntrants",
    "HostTaskMutexProbe",
    "HostSpawnSupplied",
]
PENDING = [
    "EchoTerminalSeed",
    "EchoTerminalDecoded",
    "EchoTerminalCheck",
    "HostSpawnArgs",
    "HostSpawnRequest",
    "HostSpawnRealized",
    "ThreadSpawnPost",
    "HostSpawnProgress",
    "EchoSpawnFrames",
    "HostStatsReserve",
    "HostSubsetLimit",
    "HostSubsetReserve",
    "HostTranscriptDeclarations",
    "HostCallbackReserve",
    "HostLocalTree",
    "HostEchoDeclarations",
    "HostEchoReserve",
    "HostEchoSlots",
    "HostEchoFailure",
    "HostEchoBoundary",
    "HostEchoEntrants",
    "HostSpawnSupplied",
    "HostTaskMutex",
    "HostTaskMutexDriver",
    "HostTaskMutexOwners",
    "HostTaskMutexEcho",
    "HostTaskMutexRun",
    "HostTaskMutexProbe",
]
TARGETS = {
    "HostReserve.VC.Package.Echo.Entrants": "admissible sample counters concrete",
    "HostReserve.VC.Scheduled.Mutex": "preserve fire goals obligations sufficient transfers checked Verified.pool "
    "issue simpleFire steps reachable Echo.equivalent Echo.total Echo.fromBytes "
    "Echo.captured",
    "HostLive.StaticFlow.EchoParent.Fork": "clonedArgs kinds granted dispatch agrees",
    "HostLive.StaticFlow.EchoReserve": "sender reader reserve constructorSlot updateSlot regression stats "
    "Callback.trace Callback.runs Callback.uniform",
    "HostLive.LocalReplay": "fromDrive",
    "HostReserve.VC.Package": "everySlot slotIff subsetSlot Declarations.transcript",
    "HostReserve.VC.Package.Echo": "declarations notScalar noCertification release selected verified "
    "uninhabited partition extend inspected Parent.witnessed Parent.evidence "
    "Parent.impossible",
    "Raw.Full.Goal.ExampleGoals": "sameQuestions onlyExampleTags",
    "Raw.Full.Calls.Extend": "reachLimit performLimit exhausted executeLimit enterLimit",
    "HostLive.StaticFlow.Worker.Joint.Single": "valid good counted completes certified witness same checked",
    "HostSpawn.Decoded": "clear residual classified counts prepared both fire selected progress Captures.supplies arguments",
    "Raw.Full.ThreadQuestions.SpawnPost": "erased fits unchanged widthMoved wfResult shape afterLow "
    "assigned wfFacts realized transport",
}
CONTROLS = {
    "HostTaskMutexProbe": ["echo: 35 schedules, 295 live pools, 12 controls"],
    "HostEchoEntrantsProbe": [
        (
            "Echo admitted 13 ordinary entries and rejected 13 surplus arguments, 13 arity changes, "
            "2 scalar handle inputs and 1 reversed counter pair."
        ),
    ],
    "HostEchoBoundaryProbe": [
        "Echo checked 13 of 16 bodies covering 168 of 189 goals, 40 example questions including 6 refinement duties.",
        "Matched 12 resource refusals and rejected 14 polarity, 4 contract and 1 Core edits.",
        "Verified 6 callbacks, 18 short runs and 8 controls. Parent refused MutexNew at site 12 tick 29.",
    ],
    "EchoTerminalDecodedProbe": [
        "Echo decoded terminal: capacity=1 listener=11 socket=17 cells=2 controls=4",
    ],
    "HostSpawnRealizedProbe": [
        "Spawn frames, handle grants, denial and two worker ids, scalar literal, 10 invalid inputs refused",
        "Echo spawn at 54, two moves, two copies, denial and two grants, six controls rejected",
    ],
}


def sources(args, packet):
    data, claims = packet[:2]
    known = echo.generated(args.records.resolve(), data, claims)
    for root in ROOTS:
        known.update(echo_boundaries.extend(known, root))
    return machine.closure(known, ROOTS)


def inputs(args):
    # inventory returns only the matched IDs from the Lean observation.
    # Keep the full input, including static verdicts, for the final comparison.
    observation = (args.inputs / "echo.json.lean-observation").read_bytes()
    syntax = (real.HERE / "EchoRowSyntax.lean").read_bytes()
    data = data_subset.inventory("echo", args)
    real.require(
        (args.records / "echo.json").read_bytes() == data[0], "different worker program"
    )
    real.require(
        (args.contracts / "echo" / "core.json").read_bytes() == data[0],
        "different package program",
    )
    packet = released.packet(
        argparse.Namespace(work=args.claims, reviewed=args.reviewed), "echo"
    )
    claims = released.bind("echo", packet, released.package.sources()["Makoto.Prelude"])
    real.require(
        packet[:2] == data[:2] and len(claims) == 233 and len(data[3]) == 189,
        "different Echo transcript or claim inventory",
    )
    return packet, claims, observation, syntax


def control_sources(controls):
    return {
        name: (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
        for name in controls
    }


def run_controls(tree, core, controls, probes):
    # Some probes are also theorem roots. Reuse their checked sources and
    # stage the stand-alone probes alongside them before running Lean.
    for name, source in probes.items():
        path = tree / (name + ".lean")
        if not path.exists():
            with path.open("x", encoding="utf-8") as stream:
                stream.write(source)
        real.require(path.read_text(encoding="utf-8") == source, "changed probe " + name)
    for name, expected in controls.items():
        result = machine.execute(tree, ["--run", tree / (name + ".lean"), core])
        real.require(result == expected, f"unexpected {name} result {result!r}")
        print(*result, sep="\n")
    real.require(control_sources(controls) == probes, "changed Echo probe sources")
    for name, source in probes.items():
        real.require(
            (tree / (name + ".lean")).read_text(encoding="utf-8") == source,
            "changed staged probe " + name,
        )


def check(args):
    args.inputs = args.questions / "inputs"
    tree = args.work.resolve()
    tree.mkdir()
    snapshot = inputs(args)
    probes = control_sources(CONTROLS)
    core = tree / "echo.json"
    core.write_bytes(snapshot[0][0])
    source = sources(args, snapshot)
    prior = {n: s for n, s in source.items() if n not in PENDING}
    machine.load_dependencies(
        tree,
        [args.records.resolve(), args.contracts.resolve(), args.owners.resolve()],
        prior,
    )
    machine.replay(tree, {n: source[n] for n in PENDING}, args.jobs)
    names = [
        f"Makoto.S1.{ns}.{k}" for ns, keys in TARGETS.items() for k in keys.split()
    ]
    audit = machine.scalar.verified.theorem_audit(PENDING, names, ROOTS)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    run_controls(tree, core, CONTROLS, probes)
    real.require(sources(args, snapshot) == source, "changed Echo sources")
    real.require(
        inputs(args) == snapshot and core.read_bytes() == snapshot[0][0],
        "changed Echo inputs",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument(
        "--questions",
        type=Path,
        required=True,
        help="windows-release real_goals.py output",
    )
    parser.add_argument(
        "--claims", type=Path, required=True, help="released_claims.py statements"
    )
    parser.add_argument(
        "--contracts",
        type=Path,
        required=True,
        help="trusted windows_contracts.py output",
    )
    parser.add_argument(
        "--owners", type=Path, required=True, help="trusted host_task_owners.py output"
    )
    parser.add_argument(
        "--records", type=Path, required=True, help="trusted echo_records.py output"
    )
    check(parser.parse_args())
