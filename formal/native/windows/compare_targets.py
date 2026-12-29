"""Compare both Windows entry reports and their linked schedule proofs."""

import argparse
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

import approval
import diagnostic_schedules
import receipt
import refine
import release_bundle
import write_schedules
from core_binding import encoded, run_checker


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
                    "PairNonfatal", *diagnostic_schedules.PATCH, "PairFailures", "StackUpdates", "HandleCalls",
                    "PairCoverage", "CoreSource", "OctetSource", "PairSource", "WorkspaceSource"),
}


def static_modules(kind):
    yield from STATIC[kind]
    if kind != "entries":
        yield from receipt.core_plan(kind == "writes")["modules"]


def check_modules(kind, report):
    """Use only checkout paths and the model names from this verifier."""
    shared = list(static_modules(kind))
    targets = list(refine.FIXTURES) if kind == "entries" else list(receipt.core_plan(kind == "writes")["theorems"])
    cases = {} if kind == "entries" else {key: row["frames"] for key, row in report["entries"].items()}
    request = dict(mode="modules", kind=kind, shared=shared, hashes=report.get("source_sha256", {}),
                   targets=targets, cases=cases, part=write_schedules.PART, block=refine.BLOCK_SIZE)
    if run_checker("windows/report_checks", [], [encoded(request)],
                   trailing=[refine.HERE, refine.module_path("CoreJson")]) != b"ok":
        raise ValueError("invalid proof module inventory")


def build_id(arch, origin):
    # Each producer has its own manifest and toolchain. The two authenticated
    # manifests must come from the same invocation of the workflow.
    if origin == {"unsigned": True} and origin["unsigned"] is True:
        return None
    build = receipt.producer_identity(arch, origin["run_id"], origin["attempt"], origin["commit"])
    if (origin != dict(build, manifest_sha256=origin["manifest_sha256"])
            or not re.fullmatch("[0-9a-f]{64}", origin["manifest_sha256"])):
        raise ValueError(f"unexpected producer identity for {arch}")
    return build["run_id"], build["attempt"], build["commit"]


def observations(report):
    # Local files and authenticated producer identity are checked separately.
    return {k: v for k, v in report.items() if k not in ("source_sha256", "provenance")}


def compare(mode, *inputs, **fields):
    verdict = run_checker("windows/report_checks", [], [encoded(dict(mode=mode, **fields)), *inputs])
    if verdict != b"ok":
        raise ValueError(f"invalid Windows {mode} comparison result")


def check_pair(x86, arm):
    compare("entries", fixtures=list(refine.FIXTURES.items()), inputs=refine.PAIR_INPUTS,
            left=observations(x86), right=observations(arm))
    for report in (x86, arm):
        check_modules("entries", report)
    if build_id("x86_64", x86["provenance"]) != build_id("aarch64", arm["provenance"]):
        raise ValueError("Windows reports have different provenance")


def check_statuses(statuses):
    compare("statuses", statuses)


def check_schedules(parent, digest, kind, report):
    """Bind both sets of schedule theorems to this exact entry report."""
    if kind == "writes":
        cases = list(write_schedules.CHUNKS.items())
        targets = receipt.core_plan(True)["names"]
    elif kind == "diagnostics":
        cases = [[case, name, trigger, message.hex(), live]
                 for case, (name, trigger, message, live) in diagnostic_schedules.CASES.items()]
        targets = receipt.core_plan(False)["names"]
    else:
        raise ValueError("unknown Windows schedule kind")
    compare(kind, digest=digest, parent=observations(parent), report=observations(report),
            targets=targets, cases=cases)
    check_modules(kind, report)


def read_report(directory):
    pin = (refine.ROOT / "formal/lean/lean-toolchain").read_bytes()
    result = run_checker("windows/report_checks", [], [encoded({"mode": "archive"}), pin],
                         trailing=[directory])
    digest, raw = result.split(b"\n", 1)
    return json.loads(raw), digest.decode("ascii")


def check_core(directory, report, peer=None):
    """Check the exact byte parameter shared by both targets' Validated proofs."""
    cores = {}
    for path, writers in (("diagnostics/CorePrograms.lean", False), ("writes/WriterPrograms.lean", True)):
        expected = receipt.core_programs(directory, report["entries"], writers=writers).encode()
        if (directory / path).read_bytes() != expected:
            raise ValueError(f"Lean source terms differ from the released Core in {path}")
        for name in receipt.core_plan(writers)["release"]:
            raw = receipt.read_core(directory, report["entries"], name)
            if peer is not None and peer.get(name) != raw:
                raise ValueError(f"Windows targets disagree on {name} Core bytes")
            cores[name] = raw
            source = (directory / path).with_name(name.capitalize() + "Release.lean")
            if source.read_bytes() != receipt.proof_source("release", name, raw).encode():
                raise ValueError(f"changed Core byte correspondence theorem for {name}")
    for name in receipt.core_plan(True)["names"]:
        source = directory / "writes" / f"{name.capitalize()}Source.lean"
        if source.read_bytes() != write_schedules.core_theorem(name).encode():
            raise ValueError(f"changed Core correspondence theorem for {name}")
    return cores


def recover(mode, source, message, **fields):
    try:
        return run_checker("windows/report_checks", [], [encoded(dict(mode=mode, **fields)), source])
    except ValueError as exc:
        raise ValueError(message) from exc


def check_program(path, arch, artifact):
    """Recover the full little-endian PE literal, including any trailing zeros."""
    return recover("program", path.read_bytes(), f"wrong PE declaration or bytes in {path}",
                   arch=arch, artifact=artifact)


def check_entry(path, arch, name, entry, mutations):
    binary = check_program(path, arch, entry["artifact"])
    output = bytes.fromhex(entry["stdout_hex"])
    _, expected = refine.entry_proof(arch, binary, name, output, entry["exit_status"], mutations)
    if path.read_bytes() != expected.encode():
        raise ValueError(f"entry theorems differ from the reported observations for {name}")
    return binary


def check_source(directory, module, expected):
    if (directory / f"{module}.lean").read_bytes() != expected.encode():
        raise ValueError(f"unexpected generated proof source for {module}")


def check_entries(directory, arch, report):
    inputs = {}
    for name in refine.FIXTURES:
        source = directory / f"{name.capitalize()}.lean"
        inputs[name] = check_entry(source, arch, name, report["entries"][name], report["mutations"])
    for start in range(0, 256, refine.BLOCK_SIZE):
        check_source(directory, f"Bytes{start}", refine.byte_block(start))
    check_source(directory, "Stream", refine.stream_proof())
    check_source(directory, "OutputTests", refine.output_controls(arch, inputs, report["entries"]))
    return inputs


def check_table(directory, arch, case, entry, writers):
    """Recover the witnesses and compare the complete range proofs and their union."""
    module = "".join(word.capitalize() for word in case.split("_"))
    data = directory / f"{module}Data.lean"
    raw = data.read_bytes()
    binary = recover("program", raw, f"wrong PE declaration or bytes in {data}",
                     arch=arch, artifact=entry["artifact"])
    size = entry["frames"]
    frames = json.loads(recover("frames", raw, f"wrong frame count for {case}", size=size))
    if writers:
        expected = write_schedules.graph_data(arch, binary, entry["chunks"], frames)
        render = write_schedules.graph_part
    else:
        expected = diagnostic_schedules.diagnostic_data(module, arch, binary, entry["trigger"],
                                                        bytes.fromhex(entry["message_hex"]), entry["live"], frames)
        render = diagnostic_schedules.diagnostic_part
    if raw != expected.encode():
        raise ValueError(f"wrong table data for {case}")

    parts, names, rows = [], [], []
    for start in range(0, size, write_schedules.PART):
        part = f"{module}Part{start}"
        source = (directory / f"{part}.lean").read_bytes()
        links = json.loads(recover("responses", source, f"invalid response rows in {part}",
                                   size=size, start=start, width=write_schedules.PART))
        expected, ranges = render(module, size, start, links)
        if source != expected.encode():
            raise ValueError(f"wrong range proof in {part}")
        rows.extend(links)
        parts.append(part)
        names.extend(ranges)
    if sum(map(len, rows)) != entry["responses"]:
        raise ValueError(f"wrong response count for {case}")
    if writers:
        result = directory / f"{module}Graph.lean"
        expected = write_schedules.graph_join(parts, names)
    else:
        result = directory / f"{module}Result.lean"
        expected = diagnostic_schedules.diagnostic_join(module, parts, names, size, entry["theorem"])
    if result.read_bytes() != expected.encode():
        raise ValueError(f"wrong table conclusion for {case}")
    return frames, rows


def check_controls(directory, arch, inputs, schedules, writers):
    entries = schedules["entries"]
    graphs = {case: check_table(directory, arch, case, entry, writers) for case, entry in entries.items()}
    if writers:
        images = {name: (inputs[name], entries[name]["chunks"]) for name in write_schedules.CHUNKS}
        check_source(directory, "WriterMain", write_schedules.generator_source(images, arch))
        for name, (binary, chunks) in images.items():
            _, mixed = write_schedules.mixed_proof(arch, name, binary, chunks)
            _, _, outputs = write_schedules.output_proof(name, chunks)
            check_source(directory, name.capitalize() + "Mixed", mixed)
            check_source(directory, name.capitalize() + "Writes", outputs)
    else:
        for module, code in diagnostic_schedules.control_sources(arch, inputs, graphs).items():
            check_source(directory, module, code)


def check_bindings(inputs, arch, report):
    """Rebind every proof to the producer's bytes and accepted verifier record."""
    for name, count in refine.FIXTURES.items():
        binary = (inputs / f"{name}.exe").read_bytes()
        raw = (inputs / f"{name}.ofuda").read_bytes()
        verdict = approval.parse((inputs / f"{name}.json").read_bytes())
        core, build = receipt.bind(name, count, arch, binary, raw, verdict)
        entry = report["entries"][name]
        expected = dict(core=core, toolchain=build, ofuda=verdict["ofuda"], artifact=verdict["artifact"])
        if any(entry[key] != value for key, value in expected.items()):
            raise ValueError(f"Windows proof differs from release inputs for {arch} {name}")


def check_inputs(args, arch, report):
    with tempfile.TemporaryDirectory(prefix="windows-compare-") as tmp:
        inputs = Path(tmp) / arch
        shutil.copytree(args.inputs / arch, inputs, symlinks=True)
        if refine.check_producer(args, inputs, arch) != report["provenance"]:
            raise ValueError(f"wrong Windows producer for {arch}")
        check_bindings(inputs, arch, report)


def check_archive(directory, arch, report, digest, cores):
    """Return only the schedule reports whose sources and parent digest were checked."""
    check_statuses((directory / "pair.status").read_bytes())
    inputs = check_entries(directory, arch, report)
    schedules = {}
    for kind in ("writes", "diagnostics"):
        schedule, sha256 = read_report(directory / kind)
        check_schedules(report, digest, kind, schedule)
        check_controls(directory / kind, arch, inputs, schedule, kind == "writes")
        schedules[kind] = (schedule, sha256)
    return check_core(directory, report, cores), schedules


QUALIFICATION = "windows/qualification"
REPORT = "windows-qualification.json"


def proof_claims(inputs, proofs, origins):
    """Submit only the conclusions of the already checked proof archives."""
    if refine.FIXTURES != {k: release_bundle.COUNTS[k] for k in release_bundle.CONSOLE}:
        raise ValueError("Windows proof inventory differs from the reviewed console releases")
    claims, reports = {}, {}
    cores = None
    for arch, origin in origins.items():
        directory = proofs / arch
        report, digest = read_report(directory)
        if report["architecture"] != arch or report["provenance"] != origin:
            raise ValueError(f"wrong Windows proof producer for {arch}")
        refine.check_inventory(inputs / arch, origin == {"unsigned": True})
        check_bindings(inputs / arch, arch, report)
        cores, schedules = check_archive(directory, arch, report, digest, cores)
        observations = {"entries": (report, digest), **schedules}
        claims[arch] = json.loads(run_checker(QUALIFICATION, ["proofs"], [encoded(observations)]))
        reports[arch] = report
    check_pair(reports["x86_64"], reports["aarch64"])
    return claims


def reader_claims(root, proofs, origins):
    observations, cores = {}, {}
    for arch, origin in origins.items():
        report, _ = read_report(proofs / arch)
        cores[arch], goals, digest = refine.check_reader_archive(
            proofs / arch / "reader", root / arch, arch, origin, report["entries"]["octet"]["toolchain"])
        observations[arch] = (goals, digest)
    return json.loads(run_checker(QUALIFICATION, ["reader"],
                                  [encoded(observations), cores["x86_64"], cores["aarch64"]]))


def qualification(root, run_id, attempt, commit, *, proofs, unsigned=False, operator=False,
                  delegated=None, output=None):
    if unsigned and (operator or delegated is not None or output is not None):
        raise ValueError("external approvals and publication require attestation")
    if delegated is not None:
        approval.check_delegation(delegated)
    manifests, sources, origins, readers = release_bundle.qualification_inputs(
        root, (run_id, attempt, commit), unsigned, operator)
    observations = dict(run_id=run_id, attempt=attempt, commit=commit, unsigned=unsigned,
                        operator=operator, delegated_review=delegated, manifests=manifests,
                        sources=sources, counts=release_bundle.COUNTS,
                        proofs=proof_claims(root / "inputs", proofs, origins),
                        reader=reader_claims(root / "reader", proofs, readers))
    return run_checker(QUALIFICATION, ["publish" if output else "report"], [encoded(observations)],
                       trailing=[output] if output else [])


def qualify(argv):
    parser = argparse.ArgumentParser(description="Compare signed releases and both checked proof archives.")
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--proofs", type=Path, required=True)
    parser.add_argument("--operator-env", action="store_true")
    parser.add_argument("--delegated-review", help="externally approved SHA-256 of the contributor review scope")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--output", type=Path, help="write a report for isolated signing")
    action.add_argument("--verify", type=Path, help="require a matching signed qualification file")
    receipt.add_producer_arguments(parser)
    args = parser.parse_args(argv)
    receipt.check_producer_arguments(parser, args)
    if args.unsigned and (args.output or args.verify or args.operator_env or args.delegated_review is not None):
        parser.error("unsigned comparisons cannot produce or verify a qualification")
    if args.verify and args.verify.name != REPORT:
        parser.error(f"expected {REPORT}")
    body = qualification(args.inputs, args.run_id, args.attempt, args.commit, proofs=args.proofs,
                         unsigned=args.unsigned, operator=args.operator_env,
                         delegated=args.delegated_review, output=args.output)
    if args.verify:
        receipt.verify_attestation(args.verify, body, args.run_id, args.attempt, args.commit)
    report = json.loads(body)
    print(f"Both targets agree on {len(report['entries'])} {report['review']} reviews, {report['goals']} goals "
          f"and {len(release_bundle.CONSOLE)} certified console translations plus the unreviewed reader regression")


def main():
    if sys.argv[1:2] == ["--qualify"]:
        return qualify(sys.argv[2:])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path, help="directory with x86_64 and aarch64 proof subdirectories")
    parser.add_argument("--inputs", type=Path, help="recheck the two Windows gate exports under this directory")
    receipt.add_producer_arguments(parser)
    args = parser.parse_args()
    receipt.check_producer_arguments(parser, args)
    reports = []
    cores = None
    for arch in ("x86_64", "aarch64"):
        directory = args.reports / arch
        report, digest = read_report(directory)
        if args.inputs is not None:
            check_inputs(args, arch, report)
        cores, _ = check_archive(directory, arch, report, digest, cores)
        reports.append(report)
    check_pair(*reports)
    print(f"Both Windows targets agree on {len(refine.FIXTURES)} Core identities and observations, "
          f"{len(write_schedules.CHUNKS)} writers, {len(diagnostic_schedules.CASES)} diagnostics "
          f"and {len(refine.FIXTURES)} Core equivalence proofs")


if __name__ == "__main__":
    main()
