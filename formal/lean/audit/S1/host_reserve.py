"""Lift a checked Windows program to every initial allocation cursor."""

import argparse
from pathlib import Path

import data_package
import data_subset
import real_goals as real

machine = data_package.cert.machine
PROGRAMS = {
    "files": ("HostFilesRelease", "FilesRelease.verify"),
    "crypto": ("HostCryptoRun", "CryptoRun.verifyBytes"),
    "tls": ("HostTlsWhole", "TlsWhole.verify"),
}


def sources(root):
    known = data_package.sources() | real.host_sources()
    found = {}
    todo = [root]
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
    return found


def replay(tree, name, args):
    root = "Host" + name + "Reserve"
    source = sources(root)
    prior = machine.closure(source, [PROGRAMS[args.program][0]])
    roots = [args.proof.resolve()]
    if args.finite:
        prior.update(machine.closure(source, ["HostHeapContracts"]))
        roots.append(args.finite.resolve())
    machine.load_dependencies(tree, roots, prior)
    pending = {key: text for key, text in source.items() if key not in prior}
    machine.replay(tree, pending, args.jobs)
    targets = [
        "Makoto.S1.HostLive.StaticFlow." + scope + "." + theorem
        for scope, names in (
            ("SourceReserve", ("declarations", "transfer", "allGoals", "reserve")),
            (name + "Cover", ("declarations", "reserve", "reserveCorrect")),
        )
        for theorem in names
    ]
    audit = machine.scalar.verified.theorem_audit(["HostSourceReserve", root], targets, [root])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")


PROBE = """
import HostNAMEReserve

open Makoto.S1 HostLive StaticFlow

#eval do
  let bs := (← IO.FS.readBinFile "program.json").data.toList
  unless VERIFY bs do throw (IO.userError "NAME certificate")
  let some p := WindowRows.decode bs | throw (IO.userError "NAME Core")
  let some (f : Schema.Func) := p.fns[5]? | throw (IO.userError "function declaration")
  unless HostReserve.Bridge.declarations p do throw (IO.userError "allocator signature")
  for op in [Schema.HeapOp.BoxTryNew, .VecTryReserve] do
    let changed := {p with fns := p.fns.set 5 {f with intrinsic := some (.Heap op)}}
    if HostReserve.Bridge.declarations changed || NAMECover.verify changed then
      throw (IO.userError "accepted allocator with body")
  IO.println "NAME allocation declarations checked, two invalid bodies rejected"
"""


def check(args):
    name = args.program.capitalize()
    args.inputs = args.questions / "inputs"
    record = data_subset.inventory(args.program, args)
    tree = args.work.resolve()
    tree.mkdir()
    core = tree / "program.json"
    core.write_bytes(record[0])
    replay(tree, name, args)
    probe = PROBE.replace("NAME", name).replace("VERIFY", PROGRAMS[args.program][1])
    output = machine.execute(tree, ["--stdin"], probe)
    real.require(output == [name + " allocation declarations checked, two invalid bodies rejected"],
                 f"unexpected {name} allocation result {output!r}")
    real.require(record == data_subset.inventory(args.program, args) and core.read_bytes() == record[0],
                 f"changed {name} release")
    print(*output, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--program", choices=PROGRAMS, required=True)
    parser.add_argument("--proof", type=Path, required=True, help="trusted proof directory for the selected program")
    parser.add_argument("--finite", type=Path, help="trusted allocator proof directory with matching sources")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--questions", type=Path, required=True, help="trusted real_goals.py Windows host run")
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    check(parser.parse_args())
