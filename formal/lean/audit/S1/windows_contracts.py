"""Check whole-package contracts against the reviewed Windows release inputs."""

import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from zipfile import ZipFile

import data_cert as cert
import data_package
import data_subset
import host_reserve
import real_goals as real

machine = host_reserve.machine
ROOT = "WindowsContracts"
SERVICES = ("HostGateWhole", "HostFilesReserve", "HostCryptoReserve", "HostTlsReserve")
ACCEPTED = {
    "gate", "files", "crypto", "tls", "mask", "search", "workspace", "codec", "divrem",
    "pair", "fill", "transfer", "octet", "ledger",
}
TARGETS = (
    "decoded", "modeled", "goals", "declarations", "Defined.certified", "arrayExamples",
    "sound", "scheduled", "terminating",
)
CONTROLS = (
    ("HostFiniteMaskProbe", ["mask"], [
        "Mask, 4 body questions, 2 call laws, 1 spec, 2 lemma and 4 example questions, 19 controls",
    ]),
    ("HostCodecProbe", ["codec"], [
        "Codec, 27 body, 1 law, 2 spec, 11 lemma, 12 example questions, 49 controls",
    ]),
    ("HostFiniteDivProbe", ["divrem"], [
        "DivRem, 11 body, 3 spec, 14 lemma and 14 example questions, 51 controls",
    ]),
    ("HostWorkspaceProbe", ["workspace"], [
        "workspace functions=8 bodies=3 rows=55 specs=9 examples=6 controls=10",
    ]),
    ("HostSearchProbe", ["search"], [
        "Search checked 36 body goals, 2 specification goals and 15 example questions.",
        "Rejected 38 claim edits, 213 body premise removals, 5 carrier removals and 12 package edits.",
    ]),
    ("HostLedgerProbe", ["ledger"], ["Ledger, 52 body questions, 2 call laws, 110 controls"]),
    ("HostLedgerDeclProbe", ["ledger"], ["ledger specs=3 lemmas=13 example_questions=9 controls=5"]),
    ("HostFillProbe", ["fill"], ["fill functions=10 bodies=5 rows=42 controls=6"]),
    ("HostPairProbe", ["pair", "fill"], [
        "Pair checked 12 body goals and rejected 12 formula, 27 premise, 2 table and 1 Core edits.",
        "Pair and Fill checked 20 example questions, 12 example edits and 5 quantifier controls.",
    ]),
)


def scalar_rows(name, args, raw, packet):
    program = json.loads(raw, object_pairs_hook=real.unique)
    if program["spec_fns"] or program["lemmas"]:
        return None
    names = [f["name"]["module"] + "::" + f["name"]["name"] for f in program["fns"]]
    examples = {e["name"]["module"] + "::" + e["name"]["name"] for e in program["examples"]}
    real.require(len(set(names)) == len(names) and not examples.intersection(names), f"{name}: ambiguous name")
    seen = set()
    rows = [[] for _ in names]
    with ZipFile(args.reviewed / (name + ".zip")) as archive:
        real.require(len(archive.namelist()) == len(set(archive.namelist())), f"{name}: repeated member")
        for goal in packet["obligations"]:
            owner, sep, site = goal["id"].partition("#")
            real.require(sep and site and goal["id"] not in seen and goal["status"] == "proved"
                         and not goal["axioms"], f"{name}: repeated or open goal")
            seen.add(goal["id"])
            key = goal["evidence"]
            data = archive.read(name + ".evidence/" + cert.identity.file_key(key))
            proof = json.loads(data, object_pairs_hook=real.unique)
            real.require(key == cert.identity.tagged("evidence", data) and proof["base"] == packet["base"]
                         and proof["id"] == goal["id"] and proof["goal"] == goal["goal"],
                         f"{name}: inconsistent receipt")
            if owner in examples and goal["class"] == "example":
                continue
            real.require(owner in names, f"{name}: unclassified goal {goal['id']}")
            rows[names.index(owner)].append(data)
    return rows


def released(name, args):
    data = data_subset.inventory(name, args)
    packet = json.loads(real.released_bytes(name, args), object_pairs_hook=real.unique)
    build = packet["codegen"]["target"], packet["toolchain"]["build"]
    rows = scalar_rows(name, args, data[0], packet) if name in real.WINDOWS else []
    return data, build, rows


def stage(folder, raw, rows):
    folder.mkdir()
    (folder / "core.json").write_bytes(raw)
    if rows is None:
        return
    with (folder / "counts").open("x", encoding="ascii") as counts:
        for i, row in enumerate(rows):
            print(len(row), file=counts)
            for j, data in enumerate(row):
                (folder / f"{i}.{j}.cert").write_bytes(data)


def inputs(tree, args):
    with ZipFile(args.reviewed / "octet.zip") as archive:
        data_package.compare(data_package.sources(), archive)
    entries = {}
    for name in real.SUITES["windows-release"]:
        data, build, rows = released(name, args)
        stage(tree / name, data[0], rows)
        entries[name] = (data, build, rows)
    real.require(len({entry[1] for entry in entries.values()}) == 1, "mixed target or compiler build")
    return entries


def replay(tree, args):
    source = host_reserve.sources(ROOT)
    prior = machine.closure(source, ["HostTaskCompletion"])
    machine.load_dependencies(tree, [args.proof.resolve()], prior)
    added = {n: s for n, s in source.items() if n not in prior}
    pending = added.copy()
    if args.services:
        routes = machine.closure(source, list(SERVICES))
        cached = {n: pending.pop(n) for n in routes if n in pending}
        machine.load_dependencies(tree, [args.services.resolve()], cached)
    machine.replay(tree, pending, args.jobs)
    names = ["Makoto.S1.WindowsContracts." + name for name in TARGETS]
    names += ["Makoto.S1.HostReserve.VC.Package." + name for name in (
        "Certified.witness", "Derived.settled", "Derived.fromBytes", "Mask.same", "Mask.valid", "Mask.fromBytes",
        "Mask.examplesValid", "Mask.declarationValid", "Mask.certified",
        "Workspace.certified", "Search.certified", "Ledger.certified", "DivRem.certified",
        "Codec.certified", "Codec.low", "Codec.combine", "Codec.validDeclaration",
    )]
    names += ["Makoto.S1.Raw.Full.Goal." + name for name in (
        "ArrayRecipe.certified", "ArrayExamples.verified", "PairRows.certified",
    )]
    audit = machine.scalar.verified.theorem_audit(list(added), names, [ROOT])
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")


def check(args):
    args.inputs = args.questions / "inputs"
    tree = args.work.resolve()
    tree.mkdir()
    records = inputs(tree, args)
    replay(tree, args)

    def probe(name):
        data, _, _ = records[name]
        result = machine.execute(tree, ["--run", real.HERE / (ROOT + "Probe.lean"), tree / name, name])
        expected = f"checked {name} {len(data[2])}" if name in ACCEPTED else f"refused {name}"
        real.require(result == [expected], f"unexpected result for {name}: {result!r}")
        return expected

    with ThreadPoolExecutor(max_workers=min(args.jobs, 3)) as workers:
        for result in workers.map(probe, records):
            print(result)

    def controls(item):
        label, names, expected = item
        files = [tree / name / "core.json" for name in names]
        result = machine.execute(tree, ["--run", real.HERE / (label + ".lean"), *files])
        real.require(result == expected, f"unexpected {label} results {result!r}")
        return result

    with ThreadPoolExecutor(max_workers=min(args.jobs, 3)) as workers:
        for result in workers.map(controls, CONTROLS):
            print(*result, sep="\n")
    for name, (data, build, rows) in records.items():
        real.require((data, build, rows) == released(name, args), f"{name}: changed release or observations")
        folder = tree / name
        real.require((folder / "core.json").read_bytes() == data[0], f"{name}: changed program")
        if rows is not None:
            counts = (folder / "counts").read_text().splitlines()
            real.require(counts == [str(len(row)) for row in rows], f"{name}: changed receipt counts")
            for i, row in enumerate(rows):
                for j, receipt in enumerate(row):
                    real.require((folder / f"{i}.{j}.cert").read_bytes() == receipt, f"{name}: changed receipt")
    total = sum(len(r[0][2]) for r in records.values())
    covered = sum(len(records[name][0][2]) for name in ACCEPTED)
    print(f"Windows contracts: {len(ACCEPTED)}/{len(records)} programs, {covered}/{total} bodies")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    parser.add_argument("--questions", type=Path, required=True, help="windows-release real_goals.py output")
    parser.add_argument("--proof", type=Path, required=True, help="trusted host_task_source.py output")
    parser.add_argument("--services", type=Path, help="reuse service dependencies from a trusted earlier replay")
    check(parser.parse_args())
