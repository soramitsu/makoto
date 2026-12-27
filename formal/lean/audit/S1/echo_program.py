"""Verify the Echo question table against one reviewed Windows release."""

import argparse
from pathlib import Path

import data_subset
import echo_rows
import real_goals as real
import released_claims as released

machine = released.machine
MODULES = (
    "HostEchoServeTerms", "HostEchoServeProof", "HostEchoServeRows", "HostEchoMainRows", "HostEchoMain",
    "EchoExampleValues", "EchoExampleBounds", "EchoExamplePort", "EchoSpecs", "EchoDeclarations",
    "EchoProgram", "EchoProgramTable", "EchoProgramBodies", "EchoProgramWork", "EchoProgramRelease",
)
ROOT = "EchoProgramRelease"
GOALS = {
    "EchoServeRows": ("verified", "Certificate.orderedValid", "Certificate.erased", "checked"),
    "EchoMainRows": ("justified", "valid", "verified", "workerStart", "visitsChecked", "checked"),
    "EchoProgram": ("checked", "table", "settle", "bodies", "certified"),
}
PROBES = {
    "HostEchoServeProbe": [
        ("Echo serve_connection, 20 projected questions, 116 premise deletions, 20 false claims and "
        "6 structural changes rejected"),
    ],
    "HostEchoMainProbe": [
        "Echo 10 overflow at 47 (45 binders, 69 hypotheses), 14 empty and transfer checked.",
        "Rejected 9 row edits, 4 counter edits, 3 relay edits, stale writeback, changed entry and trailing space.",
    ],
    "EchoDeclarationsProbe": [
        ("Echo 4 specification and 40 example questions in 14 cases, 44 false claims, 6 dropped guards, "
        "40 changed tags, 14 sign flips, 5 changed outcomes"),
    ],
    "EchoProgramProbe": [
        ("Echo 16 bodies, 189 function, 4 specification, 40 example questions. Rejected 16 missing bodies, "
        "16 extra bodies, wrong entry, omitted examples and trailing byte."),
    ],
}


def inputs(args):
    packet = argparse.Namespace(work=args.claims, reviewed=args.reviewed)
    data = released.packet(packet, "echo")
    claims = released.bind("echo", data, released.package.sources()["Makoto.Prelude"])
    core, transcript, bodies, ids = data_subset.inventory("echo", args)
    real.require(data[:2] == (core, transcript) and len(bodies) == 16 and len(claims) == 233
                 and len(ids) == 189 and set(ids) == {g["id"] for g in claims if g["kind"] == "function"},
                 "changed Echo release or function inventory")
    for folder in [args.static, args.ports / "proof"]:
        real.require((folder / "echo.json").read_bytes() == core, f"changed Echo Core in {folder}")
    return data, claims


def generated(ports, data, claims):
    # Regenerate all table sources from the original statements and ordered
    # term candidates before reusing the previously checked proofs.
    known = released.package.sources() | real.host_sources() | {"MakotoPkg.Defs": data[2]["definitions"]}
    for item, (name, slot, count) in echo_rows.TABLES.items():
        rows = [r for r in claims if r["item"] == name]
        real.require(len(rows) == count, f"{name} inventory")
        module = "Echo" + (item or "Row") + "Claims"
        known[module] = echo_rows.direct(rows, "." + item if item else "")
        lines = machine.execute(ports, ["--run", real.HERE / "EchoRowSyntax.lean", ports / "echo.json", str(slot)])
        known.update(echo_rows.modules(echo_rows.candidates(lines, count), rows, item))
    return known


def sources(known):
    found = {}
    todo = [ROOT, "HostReadyInputs"]
    while todo:
        name = todo.pop()
        if name in found:
            continue
        if name in known:
            text = known[name]
        else:
            text = (real.HERE / (name + ".lean")).read_text(encoding="utf-8")
        found[name] = text
        todo.extend(machine.scalar.imports(text))
    real.require(set(MODULES) <= found.keys(), "detached Echo proof")
    return found


def check(args):
    args.inputs = args.questions / "inputs"
    data, claims = inputs(args)
    tree = args.work.resolve()
    tree.mkdir()
    core = tree / "echo.json"
    core.write_bytes(data[0])
    source = sources(generated((args.ports / "proof").resolve(), data, claims))
    roots = [args.ports / "proof", args.static, args.stats, args.transfer, args.questions / "lean"]
    prior = machine.closure(source, [
        "HostReadyInputs", "HostSendLoop", "HostPortTotal", "EchoStatsRows", "EchoTransfer", "ThreadQuestionFacts",
    ])
    machine.load_dependencies(tree, roots, prior)
    pending = {name: text for name, text in source.items() if name not in prior}
    real.require(set(MODULES) <= pending.keys(), "unexpected precompiled Echo proof")
    machine.replay(tree, pending, args.jobs)
    targets = [f"Makoto.S1.HostLive.StaticFlow.{scope}.{name}" for scope, names in GOALS.items() for name in names]
    targets.extend("Makoto.S1.Raw.Full.Goal." + t for t in (
        "EchoSpecs.verified", "EchoDeclarations.verified", "EchoDeclarations.checked", "EchoDeclarations.Bundle.contracts",
    ))
    audit = machine.scalar.verified.theorem_audit(list(pending), targets, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    for name, expected in PROBES.items():
        results = machine.execute(tree, ["--run", real.HERE / (name + ".lean"), core])
        real.require(results == expected, f"unexpected {name} controls {results!r}")
        print(*results, sep="\n")
    real.require((data, claims) == inputs(args) and core.read_bytes() == data[0], "changed Echo release inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reviewed", type=Path, required=True)
    for arg, script in (
        ("claims", "windows_claims"), ("questions", "real_goals"),
        ("ports", "host_ports"), ("stats", "echo_stats_rows"), ("transfer", "echo_transfer"),
        ("static", "host_static"),
    ):
        parser.add_argument("--" + arg, type=Path, required=True, help=f"trusted {script}.py output")
    check(parser.parse_args())
