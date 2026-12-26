"""Bind the Windows qualification to both producers, their reviews and proof reports."""

import argparse
import hashlib
import json
from pathlib import Path
import zipfile

if __package__:
    from . import approval, provenance, receipt, release_bundle
    # The proof drivers import each other as standalone scripts.
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    try:
        from . import compare_targets, reader
    finally:
        sys.path.pop(0)
else:
    import approval
    import compare_targets
    import provenance
    import reader
    import receipt
    import release_bundle

REPORT = "windows-qualification.json"


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def source_claims(name, archive, inputs):
    """Compare the complete source claims. Evidence and code generation depend on the host."""
    if name in release_bundle.CONSOLE:
        for suffix in (".exe", ".ofuda"):
            filename = name + suffix
            if archive.read(filename) != (inputs / filename).read_bytes():
                raise ValueError(f"{name} machine proof covers different bytes")
    subject = archive.read("subject.json")
    doc = approval.parse(archive.read(name + ".ofuda"))
    for key in ("artifact", "base", "codegen"):
        del doc[key]
    for key in ("build", "kernel"):
        del doc["toolchain"][key]
    if name in release_bundle.PROVIDER:
        del doc["runtime"]["components"][-1]["digest"]
    for goal in doc["obligations"]:
        del goal["evidence"]
    claim = dict(subject=receipt.digest("review", subject), core=doc["core"],
                 goals=len(doc["obligations"]), claims_sha256=hashlib.sha256(canonical(doc)).hexdigest())
    if name in release_bundle.CONSOLE:
        receipt.check_seals(name, doc)
        claim["specifications"] = {s["path"]: s["digest"] for s in doc["sources"]["files"] if s["role"] == "spec"}
    return claim


def theorem_inventory(kind, report):
    """Record the named conclusions only after checking the proof archive."""
    fixed = {"architecture", "entries", "source_sha256"}
    if kind == "entries":
        fixed.update(("mutations", "provenance"))
        maps = {"read_theorems", "stream_theorems"}
        cases = {name: sorted(entry["steps"]) for name, entry in report["entries"].items()}
    else:
        fixed.add("report_sha256")
        maps = {"core_theorems", "release_theorems", "contract_theorems"}
        keys = ["theorem"]
        if kind == "writes":
            keys.extend(("mixed_theorem", "success_theorem"))
        else:
            maps.add("controls")
        cases = {name: {k: entry[k] for k in keys} for name, entry in report["entries"].items()}
    if report.keys() != fixed | maps:
        raise ValueError(f"unexpected {kind} proof report fields")
    return dict(cases=cases, **{k: report[k] for k in maps})


def proof_claims(inputs, proofs, origins):
    """Reconstruct the proof statements against the same exports used for review."""
    expected = {name: release_bundle.COUNTS[name] for name in release_bundle.CONSOLE}
    if compare_targets.refine.FIXTURES != expected:
        raise ValueError("Windows proof inventory differs from the reviewed console releases")
    claims, reports = {}, {}
    cores = None
    for arch, origin in origins.items():
        directory = proofs / arch
        report, digest = compare_targets.read_report(directory)
        if report["architecture"] != arch or report["provenance"] != origin:
            raise ValueError(f"wrong Windows proof producer for {arch}")
        compare_targets.refine.check_inventory(inputs / arch, origin == {"unsigned": True})
        compare_targets.check_bindings(inputs / arch, arch, report)
        cores, schedules = compare_targets.check_archive(directory, arch, report, digest, cores)
        checked = {"entries": (report, digest), **schedules}
        claims[arch] = dict(reports_sha256={k: sha for k, (_, sha) in checked.items()},
                            theorems={k: theorem_inventory(k, r) for k, (r, _) in checked.items()})
        reports[arch] = report
    compare_targets.check_pair(reports["x86_64"], reports["aarch64"])
    return claims


def reader_claims(root, proofs, origins):
    """Keep the unreviewed reader regression separate from the approved specification set."""
    common, reports = None, {}
    for arch, origin in origins.items():
        # proof_claims has checked all ten entries against that producer's export.
        report, _ = compare_targets.read_report(proofs / arch)
        toolchain = report["entries"]["octet"]["toolchain"]
        raw, goals, digest = reader.check_archive(
            proofs / arch / "reader", root / arch, arch, origin, toolchain)
        if common is not None and common != (raw, goals):
            raise ValueError("reader Core or ordered goals differ across targets")
        common = (raw, goals)
        reports[arch] = digest
    return dict(reviewed=False, core=receipt.digest("core", raw), goals=goals,
                theorem="translation", bound=2, reports_sha256=reports)


def qualification(root, run_id, attempt, commit, *, proofs, unsigned=False, operator=False, delegated=None):
    if unsigned and (operator or delegated):
        raise ValueError("external approvals require attestation")
    if delegated is not None:
        approval.check_delegation(delegated)
    manifests, origins, readers = {}, {}, {}
    entries = None
    for arch in provenance.RUNNERS:
        observed = {}
        inputs = root / "inputs" / arch
        for group in ("inputs", "reader", *release_bundle.GROUPS):
            directory = root / group / arch
            if not unsigned:
                manifest = provenance.verify(directory, arch, run_id, attempt, commit)
                manifests[f"{group}/{arch}"] = manifest["manifest_sha256"]
            if group in ("inputs", "reader"):
                collection = origins if group == "inputs" else readers
                collection[arch] = {"unsigned": True} if unsigned else manifest
                continue
            release_bundle.check_group(directory, arch, group, signed=not unsigned, operator=operator)
            for name in sorted(release_bundle.GROUPS[group]):
                with zipfile.ZipFile(directory / (name + ".zip")) as archive:
                    observed[name] = source_claims(name, archive, inputs)
        if entries is not None and observed != entries:
            changed = sorted(name for name in observed if entries.get(name) != observed[name])
            raise ValueError(f"Windows source claims differ across targets: {changed}")
        entries = observed
    if {k: v["goals"] for k, v in entries.items()} != release_bundle.COUNTS:
        raise ValueError("incomplete Windows qualification")
    claims = proof_claims(root / "inputs", proofs, origins)
    regression = reader_claims(root / "reader", proofs, readers)
    return canonical(dict(schema="makoto.windows.qualification.v3", repository=provenance.REPO,
                          run_id=run_id, attempt=attempt, commit=commit, stage="S0",
                          review="operator" if operator else "delegated" if delegated else "fixture",
                          delegated_review=delegated, proofs=claims,
                          regressions={"escape": regression}, manifests=manifests,
                          entries=entries, goals=sum(release_bundle.COUNTS.values())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True, help="root of inputs, reader, provider and reviewed by arch")
    parser.add_argument("--proofs", type=Path, required=True, help="root of both complete Windows proof archives")
    parser.add_argument("--operator-env", action="store_true")
    parser.add_argument("--delegated-review", help="externally approved SHA-256 of the contributor review scope")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--output", type=Path, help="write a report for isolated signing")
    action.add_argument("--verify", type=Path, help="require a matching signed qualification file")
    provenance.add_arguments(parser)
    args = parser.parse_args()
    provenance.check_arguments(parser, args)
    if args.unsigned and (args.output or args.verify or args.operator_env):
        parser.error("unsigned comparisons cannot produce or verify a qualification")
    body = qualification(args.inputs, args.run_id, args.attempt, args.commit, proofs=args.proofs,
                         unsigned=args.unsigned, operator=args.operator_env, delegated=args.delegated_review)
    if args.verify:
        if args.verify.name != REPORT:
            parser.error(f"expected {REPORT}")
        provenance.verify_attestation(args.verify, body, args.run_id, args.attempt, args.commit)
    if args.output:
        with args.output.open("xb") as out:
            out.write(body)
    report = json.loads(body)
    print(f"Both targets agree on {len(report['entries'])} {report['review']} reviews, {report['goals']} goals "
          f"and {len(release_bundle.CONSOLE)} certified console translations plus the unreviewed reader regression")


if __name__ == "__main__":
    main()
