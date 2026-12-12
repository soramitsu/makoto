"""Compare both Windows entry reports and their linked schedule proofs."""

import argparse
import hashlib
import json
from pathlib import Path
import re

import core_link
import diagnostic_schedules
import pair_controls
import pair_sweep
import provenance
import receipt
import refine
import write_schedules


# These modules are copied from the audit checkout. All other Lean files
# in each archive are generated for a particular linked executable.
STATIC = {
    "entries": (*refine.MODEL, *refine.READ_MODEL, *refine.READ_CASES, "PairExecution",
                "PairReads", "PairContract", "OctetContract"),
    "writes": (*write_schedules.MODEL, "WriteIndexed", *write_schedules.PROOF, "CoreWriter"),
    "diagnostics": (*write_schedules.MODEL, "WriteIndexed", "DiagnosticGraph", "DiagnosticPrefix",
                    "DiagnosticGenerator", "WriteInstructions", "WriteCalls", "WriteSeek", "WritePlan",
                    "DiagnosticProof", "ControlRun", *refine.READ_MODEL, "RegisterUpdates", "ReadControl",
                    "OctetNonfatal", "PairBytes", "PairNormalEof", "PairNormalHandle", "PairNormalPipe",
                    "PairNonfatal", *pair_controls.PATCH, "PairFailures", "StackUpdates", "HandleCalls",
                    "PairCoverage", "CoreSource", "OctetSource", "PairSource", "WorkspaceSource"),
}


def generated_modules(kind, entries):
    if kind == "entries":
        yield from ("Stream", "OutputTests")
        yield from (name.capitalize() for name in refine.FIXTURES)
        yield from (f"Bytes{i}" for i in range(0, 256, refine.BLOCK_SIZE))
        return
    if kind == "writes":
        yield from ("WriterMain", "WriterPrograms")
        suffixes = ("Data", "Graph", "Mixed", "Writes", "Source")
    else:
        yield from ("DiagnosticMain", "WorkspaceAll", "OctetAll", "PairAll", "CorePrograms",
                    "OctetReadParsed", "OctetReadFatal", "PairFirstReadParsed", "PairFirstReadFatal")
        suffixes = ("Data", "Result")

    for case, entry in entries.items():
        module = "".join(word.capitalize() for word in case.split("_"))
        parts = range(0, entry["frames"], write_schedules.PART)
        yield from (module + suffix for suffix in suffixes)
        yield from (f"{module}Part{i}" for i in parts)
        if case in pair_controls.FAILURES:
            yield from (module + suffix for suffix in ("Parsed", "Terminals", "Stable", "Arrivals", "All"))
            yield from (f"{module}StablePart{i}" for i in parts)
            seconds = ("Fatal",) if case == "pair_second_read" else pair_controls.PATHS
            yield from (module + a + b for a in pair_controls.PATHS for b in seconds)


def check_modules(kind, report):
    hashes = report.get("source_sha256", {})
    remaining = set(hashes)
    for module in STATIC[kind]:
        name = f"{module}.lean"
        if hashes.get(name) != hashlib.sha256((refine.HERE / name).read_bytes()).hexdigest():
            raise ValueError(f"missing or changed {kind} module {name}")
        remaining.remove(name)
    # Check parts lazily so even an implausibly large frame count fails
    # on the first absent file.
    for module in generated_modules(kind, report["entries"]):
        name = f"{module}.lean"
        if name not in remaining:
            raise ValueError(f"missing generated {kind} module {name}")
        remaining.remove(name)
    if remaining:
        raise ValueError(f"unexpected {kind} proof modules: {sorted(remaining)}")


def build_id(arch, origin):
    # Each producer has its own manifest and toolchain. The two authenticated
    # manifests must come from the same invocation of the workflow.
    if origin == {"unsigned": True}:
        return None
    build = provenance.identity(arch, origin["run_id"], origin["attempt"], origin["commit"])
    if origin != dict(build, manifest_sha256=origin["manifest_sha256"]):
        raise ValueError(f"unexpected producer identity for {arch}")
    return build["run_id"], build["attempt"], build["commit"]


def check_pair(x86, arm):
    for arch, report in (("x86_64", x86), ("aarch64", arm)):
        if report["architecture"] != arch or report["entries"].keys() != refine.FIXTURES.keys():
            raise ValueError(f"wrong architecture or incomplete Windows inventory for {arch}")
        if report["mutations"] is not True:
            raise ValueError(f"missing mutation checks for {arch}")
        if len({entry["toolchain"] for entry in report["entries"].values()}) != 1:
            raise ValueError(f"mixed compiler builds for {arch}")
        if (report["stream_theorems"] != dict(octet="stream_entry", pair="pair_stream_entry")
                or report["read_theorems"] != dict(octet="octet_read_entry", pair="pair_read_entry")):
            raise ValueError(f"missing stream or read proofs for {arch}")
        check_modules("entries", report)
    if build_id("x86_64", x86["provenance"]) != build_id("aarch64", arm["provenance"]):
        raise ValueError("Windows reports have different provenance")
    for name, count in refine.FIXTURES.items():
        left, right = x86["entries"][name], arm["entries"][name]
        for key in ("core", "exit_status", "stdout_hex", "obligations", "reference_cases"):
            if left[key] != right[key]:
                raise ValueError(f"Windows targets disagree on {name} {key}")
        output = bytes.fromhex(left["stdout_hex"])
        cases = {case for case, _, _ in refine.cases(name, output, left["exit_status"])}
        expected_samples = {"octet": 257, "pair": len(refine.PAIR_INPUTS)}.get(name, 1)
        if left["reference_cases"] != expected_samples:
            raise ValueError(f"incomplete Core comparison for {name}")
        if left["obligations"] != count or not (left["steps"].keys() == right["steps"].keys() == cases):
            raise ValueError(f"different obligations or execution cases for {name}")
        for entry in (left, right):
            if any(type(n) is not int or n < 1 for n in entry["steps"].values()):
                raise ValueError(f"invalid transition counts for {name}")


def check_statuses(statuses):
    # Equal archives can both be truncated. Check the complete ordered domain.
    if len(statuses) != pair_sweep.COUNT:
        raise ValueError("incomplete pair sweep")
    for index, status in enumerate(statuses):
        if index < 65536:
            first, second = divmod(index, 256)
        else:
            first, second = (index - 65536 if index < 65792 else 23), 7
        if status != (first - second) % 256:
            raise ValueError(f"incorrect pair status at index {index}")


def check_schedules(parent, digest, kind, report):
    """Bind both sets of schedule theorems to this exact entry report."""
    if report["architecture"] != parent["architecture"] or report["report_sha256"] != digest:
        raise ValueError(f"wrong entry report for {kind}")
    writers = kind == "writes"
    controls = dict(workspace="workspace_all", octet="octet_all", octet_read="octet_read_fatal",
                    pair_first_read="pair_first_read_fatal", pair_second_read="pair_second_read_fatal",
                    pair="pair_normal", pair_all="pair_all", pair_first_alloc="pair_first_alloc_failure",
                    pair_second_alloc="pair_second_alloc_failure")
    if not writers and report.get("controls") != controls:
        raise ValueError("missing diagnostic control proofs")
    if report.get("core_theorems") != core_link.theorems(writers):
        raise ValueError("missing Core equivalence proofs")
    cases = write_schedules.CHUNKS if writers else diagnostic_schedules.CASES
    if report["entries"].keys() != cases.keys():
        raise ValueError(f"incomplete {kind} inventory")
    for name, result in report["entries"].items():
        if writers:
            entry = parent["entries"][name]
            chunks = write_schedules.split_output(name, bytes.fromhex(entry["stdout_hex"]))
            expected = dict(artifact=entry["artifact"], chunks=chunks, theorem=f"{name}_writes",
                            success_theorem=f"{name}_successful_writes", mixed_theorem=f"{name}_mixed_writes")
        else:
            fixture, fields, message, live = cases[name]
            expected = dict(artifact=parent["entries"][fixture]["artifact"], trigger=fields,
                            live=live, message_hex=message.hex(), theorem=f"{name}_diagnostic")
        for key in ("frames", "responses"):
            count = result[key]
            if type(count) is not int or count < 1:
                raise ValueError(f"invalid {key} count for {name}")
            expected[key] = count
        if result != expected:
            raise ValueError(f"wrong linked {kind} proof for {name}")
    check_modules(kind, report)


def read_report(directory):
    def read(path):
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"missing or invalid archive file {path}")
        return path.read_bytes()

    if read(directory / "lean-toolchain") != (refine.ROOT / "formal/lean/lean-toolchain").read_bytes():
        raise ValueError(f"wrong Lean toolchain in {directory}")
    raw = read(directory / "results.json")
    report = json.loads(raw)
    hashes = {p.name: hashlib.sha256(read(p)).hexdigest() for p in directory.glob("*.lean")}
    if hashes != report["source_sha256"]:
        raise ValueError(f"changed or missing proof sources in {directory}")
    return report, hashlib.sha256(raw).hexdigest()


def check_core(directory, report):
    for path, writers in (("diagnostics/CorePrograms.lean", False), ("writes/WriterPrograms.lean", True)):
        expected = core_link.programs(directory, report["entries"], writers=writers).encode()
        if (directory / path).read_bytes() != expected:
            raise ValueError(f"Lean source terms differ from the released Core in {path}")
    for name in core_link.WRITERS:
        source = directory / "writes" / f"{name.capitalize()}Source.lean"
        if source.read_bytes() != write_schedules.core_theorem(name).encode():
            raise ValueError(f"changed Core correspondence theorem for {name}")


def check_program(path, arch, artifact):
    """Recompute the artifact digest from the actual little-endian PE literal."""
    declarations = [s for s in path.read_text(encoding="utf-8").splitlines() if s.startswith("def program ")]
    if len(declarations) != 1:
        raise ValueError(f"missing or duplicate program in {path}")
    match = re.fullmatch(r"def program := loadPE (true|false) ([0-9]+) 0x([0-9a-f]+)", declarations[0])
    if not match or (match[1] == "true") != (arch == "aarch64"):
        raise ValueError(f"wrong PE declaration in {path}")
    binary = bytes.fromhex(match[3])[::-1]
    if str(len(binary)) != match[2] or receipt.digest("artifact", binary) != artifact:
        raise ValueError(f"wrong PE bytes in {path}")


def check_programs(directory, report):
    def check(path, name):
        check_program(directory / path, report["architecture"], report["entries"][name]["artifact"])

    for name in refine.FIXTURES:
        check(f"{name.capitalize()}.lean", name)
    for name in write_schedules.CHUNKS:
        for suffix in ("Data", "Mixed"):
            check(f"writes/{name.capitalize()}{suffix}.lean", name)
    for case, (name, _, _, _) in diagnostic_schedules.CASES.items():
        module = "".join(word.capitalize() for word in case.split("_"))
        check(f"diagnostics/{module}Data.lean", name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path, help="directory with x86_64 and aarch64 proof subdirectories")
    args = parser.parse_args()
    reports = []
    for arch in ("x86_64", "aarch64"):
        directory = args.reports / arch
        report, digest = read_report(directory)
        check_statuses((directory / "pair.status").read_bytes())
        for kind in ("writes", "diagnostics"):
            schedules, _ = read_report(directory / kind)
            check_schedules(report, digest, kind, schedules)
        check_core(directory, report)
        check_programs(directory, report)
        reports.append(report)
    check_pair(*reports)
    print(f"Both Windows targets agree on {len(refine.FIXTURES)} Core identities and observations, "
          f"{len(write_schedules.CHUNKS)} writers, {len(diagnostic_schedules.CASES)} diagnostics "
          f"and {len(core_link.FIXTURES)} Core equivalence proofs")


if __name__ == "__main__":
    main()
