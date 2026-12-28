"""Kernel replay of the package verifier, with direct and bounds receipts."""
import argparse
import json
from pathlib import Path
import os
import subprocess
import tempfile
from functools import lru_cache
from zipfile import ZipFile

import data_cert as cert


HERE = Path(__file__).resolve().parent
MODULES = ("DataPackage", "DataCertBounds", "DataPackageBounds", "DataCertBoundCases", "DataPackageCases",
           "DataCallInstance", "OctetData", "OctetItems", "OctetEvidence", "OctetResult",
           "OctetAsked", "OctetMatrices", "OctetProof", "ProductBounds", "DataPackageFiles",
           "DataGhostSound", "DataGhostCases", "DataLemmaLaw", "DataLemmaSum",
           "DataLemmaDigitsMath", "DataLemmaDigitsCore", "DataLemmaDigits", "DataLemmaDigitsModel",
           "DataLawRoutes", "DataPackageLaws", "DataLawCases", "DataGuarded", "DataGuardedCases", "OctetReader",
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
           "Package.Defined.correct",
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


@lru_cache(maxsize=1)
def build_service():
    folder = tempfile.TemporaryDirectory(prefix="s1-service-")
    subprocess.run(["sh", HERE / "service/build.sh", folder.name], check=True)
    return folder


def native(command, *parts):
    """Keep the existing proof-tree API while sharing the Makoto package checks."""
    driver = os.environ.get("S1_SERVICE_DRIVER") or Path(build_service().name) / "target/debug/s1_service"
    with tempfile.TemporaryDirectory(prefix="s1-bind-") as tmp:
        args = [driver, command]
        for i, value in enumerate(parts):
            if isinstance(value, bytes):
                path = Path(tmp) / str(i)
                path.write_bytes(value)
                value = path
            args.append(value)
        result = subprocess.run(args, capture_output=True)
        cert.check(result.returncode == 0, result.stderr.decode(errors="replace").strip())
        return result.stdout


def literal(text, name):
    return native("literal", name, text.encode())


def compare_reader(modules, core):
    return native("reader", core, modules["EscapeComplete"].encode()).decode().strip()


def compare_archive(pkg, archive, *args):
    names = archive.namelist()
    cert.check(len(names) == len(set(names)), "duplicate archive member")
    doc = archive.read(pkg + ".ofuda")
    with tempfile.TemporaryDirectory(prefix="s1-receipts-") as tmp:
        for key in native("keys", pkg, doc).decode("ascii").splitlines():
            (Path(tmp) / key).write_bytes(archive.read(f"{pkg}.evidence/{key}"))
        return json.loads(native(pkg, doc, tmp, *args))


def compare(modules, archive):
    """Bind just this Core and the two selected files, without checking signatures or PE properties."""
    return compare_archive("octet", archive, modules["OctetData"].encode(), modules["OctetEvidence"].encode())


def transfer_examples(program, observed):
    native("examples", json.dumps(program).encode(), json.dumps(observed).encode())


def transfer_inputs(folder, core, archive):
    """Prepare receipts in Ofuda order. Lean separately decides the example questions."""
    folder.mkdir()
    return compare_archive("transfer", archive, core, folder)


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
