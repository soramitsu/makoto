"""Replay both Echo environment readers, rebuilding the shared parser table."""

import argparse
from pathlib import Path

import echo_model
import echo_rows
import host_static
import real_goals as real
import released_claims as released

machine = host_static.machine


def sources(names):
    return {n: (real.HERE / (n + ".lean")).read_text(encoding="utf-8") for n in names}


def cache(tree, static, modules, definitions):
    # Both the host and ordinary proofs must use the same data semantics.
    # The host audit does not need the generated library's termination module.
    prior = released.package.sources()
    symbols = {**prior, **modules, "MakotoPkg.Defs": definitions}
    parents = machine.closure(symbols, [*modules, "MakotoPkg.Defs"])
    termination = "Makoto.Proof.Termination"
    target = tree / "parents"
    target.mkdir()
    machine.load_dependencies(
        target, [static], {n: text for n, text in parents.items() if n in prior and n != termination}
    )
    machine.replay(target, {termination: prior[termination]}, 1)
    return target


def add_host(tree, static):
    host = sources((*host_static.MODULES, "HostLiveInputs", "HostReadyInputs"))
    parents = machine.closure(
        {**released.package.sources(), **real.host_sources(), **host},
        ["HostDirectStep", "HostLoanJoin", "HostBorrow", "HostGuardRows", "HostReadyInputs"],
    )
    extra = {}
    for name, text in parents.items():
        path = tree / machine.loans.proof.file(name)
        if path.exists():
            real.require(path.read_text(encoding="utf-8") == text, f"changed shared source {name}")
        else:
            extra[name] = text
    machine.load_dependencies(tree, [static], extra)


def check(args):
    packet = argparse.Namespace(work=args.claims.resolve(), reviewed=args.reviewed.resolve())
    data = released.packet(packet, "echo")
    claims = released.bind("echo", data, released.package.sources()["Makoto.Prelude"])
    name, slot, count = echo_rows.TABLES[""]
    rows = [r for r in claims if r["item"] == name]
    real.require(len(claims) == 233 and len(rows) == count, "changed Echo inventory")
    static = args.static.resolve()
    real.require((static / "echo.json").read_bytes() == data[0], "changed static Echo Core")
    root = args.work.resolve()
    root.mkdir()
    tree = root / "proof"
    first = sources((*echo_model.MODULES, "EchoRowFacts", "EchoRowBridge"))
    first["EchoRowClaims"] = echo_rows.direct(rows)
    definitions = data[2]["definitions"]
    base = cache(root, static, first, definitions)
    prefix = echo_model.GOAL + "EchoRows."
    released.replay(tree, base, first, [prefix + "total"], ["EchoRowBridge", "EchoRowClaims"], definitions)
    add_host(tree, static)
    core = tree / "echo.json"
    core.write_bytes(data[0])
    syntax = machine.execute(tree, ["--run", real.HERE / "EchoRowSyntax.lean", core, str(slot)])
    generated = echo_rows.modules(echo_rows.candidates(syntax, count), rows)
    generated.update(sources((
        "HostPortRows", "HostBorrowFlow", "HostPortRun", "HostIntegerEntry", "HostPortEntries", "HostPortTyped",
        "HostTimeAllowance", "HostLeafBound", "HostTimedChild", "HostTimedDirect",
        "HostUniformBytes", "HostByteBound", "HostTimedEdges", "HostTimedChecks", "HostPortTotal",
    )))
    machine.replay(tree, generated, args.jobs)
    targets = [prefix + "complete", prefix + "certified", "Makoto.S1.HostLive.StaticFlow.Sequence.borrowChecks"]
    targets.extend("Makoto.S1.HostLive.StaticFlow.PortRows." + n for n in (
        "checked", "fixed", "executes", "certified", "entriesChecked", "typed",
    ))
    targets.extend("Makoto.S1.HostLive.StaticFlow.PortRows." + n for n in ("terminates", "complete"))
    targets.extend("Makoto.S1.HostLive.StaticFlow.IntegerEntry." + n for n in ("entry", "returned", "integerResult"))
    targets.extend("Makoto.S1.HostLive.StaticFlow.Sequence." + n for n in (
        "reserve", "timedStep", "Bound.pos", "Bound.mono", "Leaf.bound", "TimedChild.time",
        "timedChildStep", "timedDirectStep", "uniformSlices", "uniformBytes", "withEdge", "timedChecks",
    ))
    audit = machine.scalar.verified.theorem_audit(list(generated), targets, ["HostPortTotal"])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    results = machine.execute(tree, ["--run", real.HERE / "HostPortProbe.lean", core])
    real.require(results == [
        "Echo 8, 9 and 17, 47 checked rows, 2 selected caller pairs, 3 same-count edits, 2 wrong edges and invalid bytes rejected"
    ], "changed reader controls")
    print(*results, sep="\n")
    entries = machine.execute(tree, ["--run", real.HERE / "HostPortEntryProbe.lean", core])
    real.require(entries == [
        "Echo entries 8 and 9 checked with 47 rows, 6 signature edits and 2 result mismatches rejected"
    ], "changed entry controls")
    print(*entries, sep="\n")
    real.require(
        data == released.packet(packet, "echo") and core.read_bytes() == data[0] == (static / "echo.json").read_bytes(),
        "changed inputs",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--static", type=Path, required=True, help="trusted host_static.py proof directory")
    parser.add_argument("--claims", type=Path, required=True, help="output directory of windows_claims.py")
    parser.add_argument("--reviewed", type=Path, required=True, help="reviewed Echo archive directory")
    check(parser.parse_args())
