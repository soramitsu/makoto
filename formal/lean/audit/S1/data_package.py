"""Kernel replay of the package verifier, with direct and bounds receipts."""
import argparse
import json
from pathlib import Path
import re
from zipfile import ZipFile

import data_cert as cert


HERE = Path(__file__).resolve().parent
MODULES = ("DataPackage", "DataCertBounds", "DataPackageBounds", "DataCertBoundCases", "DataPackageCases",
           "DataCallInstance", "OctetData", "OctetItems", "OctetEvidence", "OctetResult",
           "OctetAsked", "OctetMatrices", "OctetProof", "ProductBounds", "DataPackageFiles",
           "DataGhostSound", "DataGhostCases", "DataLemmaLaw", "DataLemmaSum",
           "DataLemmaDigitsMath", "DataLemmaDigitsCore", "DataLemmaDigits", "DataLemmaDigitsModel",
           "DataCountdown", "DataLawRoutes", "DataPackageLaws", "DataLawCases", "DataGuarded", "DataGuardedCases", "OctetReader",
           "OctetComplete", "EscapeComplete", "DataWorkspaceModel", "DataExampleGoals", "DataLemmaQuestions",
           "DataSpecQuestions", "DataScalarExamples", "DataExampleFiles", "ReaderExamples", "EscapeExamples",
           "DataExampleTranscript", "TransferKernel", "DataConst", "DataConstCases", "DataBoxOracle", "DataBoxOracleStep",
           "DataBoxOracleRun", "DataBoxOracleEntry", "DataBoxOracleOwners")
SPACE = "Makoto.S1.Raw.Full.Goal."
TARGETS = ("Package.correct", "Package.boundsCorrect", "Package.filesCorrect", "Cert.Steps.packageCorrect",
           "Cert.Steps.missingLast", "Cert.Steps.extraLast", "Cert.Steps.missingProof",
           "Cert.Steps.spuriousProof", "Cert.Steps.invalidCore", "Cert.Bounds.Cases.accepted",
           "Cert.Bounds.Cases.valid", "Cert.Bounds.Cases.refused", "Cert.Bounds.Cases.malformed",
           "Cert.Bounds.Cases.missing", "Cert.Bounds.Cases.shortDepth", "Cert.Octet.boundaryResult",
           "Ghost.sound", "Ghost.Cases.erased", "Law.valid", "SumLaw.valid", "DigitLaw.valid", "Laws.existsMeaning",
           "Countdown.follows", "Countdown.unique", "Package.Defined.correct",
           "Law.Cases.verified", "Law.Cases.changed", "Law.Cases.fresh", "Law.Cases.malformed",
           "Package.Guarded.valid", "Package.Guarded.Cases.refused", "Cert.Octet.reads", "Cert.Octet.complete",
           "Package.Escape.complete", "WorkspaceModel.follows", "ExampleGoals.meaning", "LemmaQuestions.conclusion",
           "SpecQuestions.literalMeans", "SpecQuestions.smaller", "SpecQuestions.resultRange",
           "ExampleGoals.Scalar.correct", "ExampleGoals.Scalar.filesCorrect", "ExampleGoals.Scalar.Readers.octet",
           "ExampleGoals.Scalar.Readers.escape", "ExampleGoals.Scalar.Readers.refused", "Package.Escape.Examples.complete",
           "ExampleGoals.unchanged", "ExampleGoals.transcriptMeaning", "Cert.Transfer.function")


def sources():
    """Collect just the transitive imports of these tests, including the proof kernel."""
    new = {name: (HERE / (name + ".lean")).read_text(encoding="utf-8") for name in MODULES}
    known = {**cert.sources(), **cert.goal.sources(), **cert.goal.parents(), **new}
    todo = list(MODULES)
    used = {}
    while todo:
        name = todo.pop()
        if name in used:
            continue
        if name in known:
            text = known[name]
        elif (HERE / (name + ".lean")).is_file():
            text = (HERE / (name + ".lean")).read_text(encoding="utf-8")
        else:
            text = (HERE.parents[1] / (name.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
        used[name] = text
        todo.extend(cert.machine.scalar.imports(text))
    return used


def audit():
    targets = [SPACE + t for t in TARGETS]
    targets.extend("Makoto.S1.Raw.Full.Constant." + name
                   for name in ("limits", "typed", "live", "owners", "Cases.accepted", "Cases.refused", "Cases.loan"))
    targets.extend("Makoto.S1.Raw.Full.BoxOracle." + name
                   for name in ("drawn", "lawful", "checked", "progresses", "safety", "fromBytes", "owners"))
    targets.extend("Makoto.S1.Raw.Full.Calls.Example." + name
                   for name in ("observesBoolean", "wrongPrint", "observesText"))
    return cert.machine.scalar.verified.theorem_audit(
        MODULES, targets, ["DataPackageBounds", "DataCertBoundCases", "DataPackageCases", "DataCallInstance",
                           "OctetComplete", "DataPackageFiles", "DataGhostCases", "DataLawCases",
                           "DataLemmaDigitsModel", "DataGuardedCases", "EscapeComplete",
                           "DataExampleGoals", "DataLemmaQuestions", "DataSpecQuestions",
                           "DataExampleFiles", "ReaderExamples", "EscapeExamples", "DataExampleTranscript",
                           "TransferKernel", "DataBoxOracleOwners", "DataConstCases"])


def literal(text, name):
    """Read a packed fixture as bytes, retaining any high zero bytes."""
    match = re.search(rf"^def {name} : List UInt8 :=\s*(?:Cert\.)?Steps\.unpack (\d+) (0x[0-9a-f]+)$", text, re.M)
    cert.check(match is not None, "missing literal " + name)
    return int(match[2], 16).to_bytes(int(match[1]), "little")


def compare_reader(modules, core):
    cert.check(core == literal(modules["EscapeComplete"], "core"), "different escape Core")
    return cert.identity.tagged("core", core)


def unique(pairs):
    obj = dict(pairs)
    cert.check(len(obj) == len(pairs), "duplicate field")
    return obj


def compare(modules, archive):
    """Bind just this Core and these two files to a supplied Windows release.

    This comparison checks no signature, PE property or other goal.
    """
    core = cert.identity.tagged("core", literal(modules["OctetData"], "core"))
    names = archive.namelist()
    cert.check(len(names) == len(set(names)), "duplicate archive member")
    doc = json.loads(archive.read("octet.ofuda"), object_pairs_hook=unique)
    cert.check(doc["package"]["name"] == "octet" and doc["codegen"]["target"] == "x86_64-pc-windows-msvc"
               and doc["core"] == core and doc["assumptions"] == [], "wrong subject or assumptions")
    prefix = "main::boundary#"
    goals = [g for g in doc["obligations"] if g["id"].startswith(prefix)]
    cert.check(len(goals) == 2, "boundary obligation count")
    for i, g in enumerate(goals):
        raw = literal(modules["OctetEvidence"], f"file{i}")
        key = cert.identity.tagged("evidence", raw)
        receipt = json.loads(raw, object_pairs_hook=unique)
        cert.check(g["evidence"] == key and g["status"] == "proved" and g["axioms"] == []
                   and g["class"] == "postcondition"
                   and g["id"] == receipt["id"] and g["goal"] == receipt["goal"]
                   and doc["base"] == receipt["base"], f"wrong boundary claim {i}")
        cert.check(archive.read("octet.evidence/" + cert.identity.file_key(key)) == raw,
                   f"changed boundary certificate {i}")
    return dict(core=core, evidence=[g["evidence"] for g in goals])


def transfer_examples(program, observed):
    """Each transfer example contributes its type and outcome questions, in declaration order."""
    names = [e["name"]["module"] + "::" + e["name"]["name"] for e in program["examples"]]
    expected = [f"{name}#d.example.{i}" for name in names for i in (1, 2)]
    cert.check(len(names) == len(set(names)) == 4 and expected == observed, "different transfer examples")


def transfer_inputs(folder, core, archive):
    """Read the function receipts in Ofuda order. Lean separately decides the example questions."""
    def parse(raw):
        return json.loads(raw, object_pairs_hook=unique)

    cert.check(len(archive.namelist()) == len(set(archive.namelist())), "duplicate archive member")
    doc = parse(archive.read("transfer.ofuda"))
    p = parse(core)
    cert.check(p["package"] == doc["package"]["name"] == "transfer"
               and doc["codegen"]["target"] in ("x86_64-pc-windows-msvc", "aarch64-pc-windows-msvc")
               and doc["core"] == cert.identity.tagged("core", core)
               and doc["assumptions"] == [] and type(doc["toolchain"]["ukehi_rules"]) is int
               and doc["toolchain"]["ukehi_rules"] == 1,
               "wrong transfer Core, target, assumptions or profile")
    names = [f["name"]["module"] + "::" + f["name"]["name"] for f in p["fns"]]
    examples = {e["name"]["module"] + "::" + e["name"]["name"] for e in p["examples"]}
    cert.check(len(set(names)) == len(names) and not examples.intersection(names), "ambiguous function")
    counts = [0] * len(names)
    example_ids = []
    seen = set()
    folder.mkdir()
    (folder / "core.json").write_bytes(core)
    for g in doc["obligations"]:
        name, sep, site = g["id"].partition("#")
        cert.check(sep and site and g["id"] not in seen and g["status"] == "proved" and g["axioms"] == [],
                   "repeated, unnamed or open claim")
        seen.add(g["id"])
        key = g["evidence"]
        raw = archive.read("transfer.evidence/" + cert.identity.file_key(key))
        c = parse(raw)
        cert.check(key == cert.identity.tagged("evidence", raw) and c["base"] == doc["base"]
                   and c["id"] == g["id"] and c["goal"] == g["goal"] and c["profile"] == "makoto-linear/3",
                   "different receipt identity")
        if name in examples and g["class"] == "example":
            example_ids.append(g["id"])
            continue
        cert.check(name in names and c["translation"] == "direct", "unsupported declaration or selector")
        i = names.index(name)
        (folder / f"{i}.{counts[i]}.cert").write_bytes(raw)
        counts[i] += 1
    transfer_examples(p, example_ids)
    cert.check(sum(counts) == 20, "different transfer inventory")
    (folder / "counts").write_text("".join(f"{n}\n" for n in counts), encoding="ascii")
    return dict(core=doc["core"], counts=counts, examples=example_ids)


def transfer(tree, core, bundle):
    folder = tree / "transfer"
    with ZipFile(bundle) as archive:
        observed = transfer_inputs(folder, core.read_bytes(), archive)
    vm = "DataPackageFilesVM.lean"
    source = (HERE / vm).read_bytes()
    (tree / vm).write_bytes(source)
    lines = cert.machine.execute(tree, ["--run", vm, str(folder)])
    cert.check(lines == ["transfer 10 20 8 8"], "different package result")
    return dict(**observed, vm=cert.digest(source), observed=lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory for Lean sources, objects and logs")
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
    parser.add_argument("--octet", type=Path, help="also compare the embedded data with the original Windows octet.zip")
    parser.add_argument("--escape", type=Path, help="canonical escape.json from the Windows reader comparison")
    parser.add_argument("--transfer", type=Path, help="also replay the function receipts from Windows transfer.zip")
    parser.add_argument("--core", type=Path, help="canonical transfer.json emitted for this release")
    args = parser.parse_args()
    if bool(args.core) != bool(args.transfer):
        parser.error("--transfer and --core must be supplied together")
    tree = args.work.resolve()
    tree.mkdir()
    modules = sources()
    reader = compare_reader(modules, args.escape.read_bytes()) if args.escape else None
    binding = None
    if args.octet:
        with ZipFile(args.octet) as archive:
            binding = compare(modules, archive)
    proof = cert.machine.replay(tree, modules, args.jobs)
    result = cert.machine.execute(tree, ["--stdin"], audit())
    cert.check(len(result) == 1 and result[0].startswith("Audited "), "unexpected theorem dependency audit result")
    observed = transfer(tree, args.core, args.transfer) if args.transfer else None
    cert.check(sources() == modules, "input sources changed during replay")
    report = dict(inputs=cert.machine.digests(modules), replay=proof, audit=result, octet=binding,
                  escape=reader, transfer=observed)
    (tree / "report.json").write_bytes(cert.machine.scalar.canonical(report))
    print(f"Replayed {len(modules)} modules with leanchecker. {result[0]}")


if __name__ == "__main__":
    main()
