"""Cross-check both Windows producers and bind the final qualification to their six manifests."""

import argparse
import hashlib
import json
from pathlib import Path
import zipfile

if __package__:
    from . import approval, provenance, receipt, release_bundle
else:
    import approval
    import provenance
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
    return dict(subject=receipt.digest("review", subject), core=doc["core"],
                goals=len(doc["obligations"]), claims_sha256=hashlib.sha256(canonical(doc)).hexdigest())


def qualification(root, run_id, attempt, commit, *, unsigned=False, operator=False, delegated=None):
    if unsigned and (operator or delegated):
        raise ValueError("external approvals require attestation")
    if delegated is not None:
        approval.check_delegation(delegated)
    manifests = {}
    entries = None
    for arch in provenance.RUNNERS:
        observed = {}
        inputs = root / "inputs" / arch
        for group in ("inputs", *release_bundle.GROUPS):
            directory = root / group / arch
            if not unsigned:
                manifest = provenance.verify(directory, arch, run_id, attempt, commit)
                manifests[f"{group}/{arch}"] = manifest["manifest_sha256"]
            if group == "inputs":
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
    return canonical(dict(schema="makoto.windows.qualification.v1", repository=provenance.REPO,
                          run_id=run_id, attempt=attempt, commit=commit, stage="S0",
                          review="operator" if operator else "delegated" if delegated else "fixture",
                          delegated_review=delegated,
                          manifests=manifests, entries=entries, goals=sum(release_bundle.COUNTS.values())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True, help="root of inputs, provider and reviewed by arch")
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
    body = qualification(args.inputs, args.run_id, args.attempt, args.commit,
                         unsigned=args.unsigned, operator=args.operator_env, delegated=args.delegated_review)
    if args.verify:
        if args.verify.name != REPORT:
            parser.error(f"expected {REPORT}")
        provenance.verify_attestation(args.verify, body, args.run_id, args.attempt, args.commit)
    if args.output:
        with args.output.open("xb") as out:
            out.write(body)
    report = json.loads(body)
    print(f"Both targets agree on {len(report['entries'])} {report['review']} reviews and {report['goals']} goals")


if __name__ == "__main__":
    main()
