"""Collect reproducible releases and check their authenticated Windows exports.

These archives are separate from the unreviewed console refinement inputs.
The producer has already run Kamotsu verify twice. A manifest signature
authenticates the producing workflow, never a specification reviewer's key.
"""
import argparse
import json
from pathlib import Path
import sys
import zipfile

if __package__:
    from . import approval, receipt
else:
    import approval
    import receipt


CONSOLE = {"transfer", "search", "divrem", "mask", "codec", "fill", "ledger", "pair", "octet", "workspace"}
SERVICES = {"files", "gate", "echo"}
PROVIDER = {"crypto", "tls"}
GROUPS = {"reviewed": CONSOLE | SERVICES, "provider": PROVIDER}
COUNTS = {"transfer": 28, "search": 53, "divrem": 42, "mask": 11, "codec": 52,
          "fill": 54, "ledger": 77, "octet": 11, "workspace": 80, "pair": 20,
          "gate": 8, "files": 16, "echo": 233, "crypto": 43, "tls": 119}
REVIEWS = approval.REVIEWS
WINDOWS = Path(__file__).resolve().parents[3] / "crates/makoto-cgen/src/recipe/windows"
TLS_REPORT = "tls-trace.json"


def require(condition, what):
    if not condition:
        raise ValueError(what)


def export(destination, package, generation, verdict, *, review=None, provider=None):
    """Include each witness so a verifier can replay the downloaded generation."""
    name = package.name
    destination.mkdir(parents=True, exist_ok=True)
    entries = {f.relative_to(generation).as_posix(): f.read_bytes()
               for f in generation.rglob("*") if f.is_file()}
    entries["Kamotsu.lock"] = (package / "Kamotsu.lock").read_bytes()
    entries["verify.json"] = json.dumps(verdict, sort_keys=True).encode()
    if review is not None:
        subject, signatures = review
        entries["subject.json"] = subject
        for signature in signatures.glob("*.sig"):
            entries["reviews/" + signature.name] = signature.read_bytes()
    if provider is not None:
        entries["provider.lock"] = provider
    with zipfile.ZipFile(destination / (name + ".zip"), "x") as archive:
        for filename, data in sorted(entries.items()):
            archive.writestr(zipfile.ZipInfo(filename), data, compress_type=zipfile.ZIP_DEFLATED)


def check_release(archive, arch, name):
    # Read each ZIP member by index. A filename lookup alone would hide
    # repeated entries before the checker sees the complete inventory.
    fixture = approval.fixture(name in PROVIDER)
    members = archive.infolist()
    request = receipt.encoded(dict(name=name, arch=arch, fixture=fixture,
                                   files=[item.filename for item in members]))
    count = int(receipt.run_checker(approval.CHECKER, ["bundle"],
                                    [request, *(archive.read(item) for item in members)]))
    policy = REVIEWS / "policies" / (approval.policy_name(name) + ".toml")
    signature = fixture["approvals"][name]["signature"]
    approval.check_signatures(archive.read("subject.json"), policy.read_text(encoding="utf-8"),
                              {fixture["reviewer"]: signature}, operator=False)
    return count


def check_group(directory, arch, group, *, signed, operator=False):
    request = receipt.encoded(dict(group=group, signed=signed, operator=operator))
    names = json.loads(receipt.run_checker(approval.CHECKER, ["inventory"], [request],
                                           trailing=[directory.as_posix()]))
    records = {}
    inputs = approval.operator_inputs() if operator else None
    provider = None
    for name in names:
        with zipfile.ZipFile(directory / (name + ".zip")) as archive:
            count = check_release(archive, arch, name)
            if operator:
                records[name] = approval.record(name, archive.read("subject.json"), inputs)
            if group == "provider":
                lock = archive.read("provider.lock")
                require(provider is None or lock == provider, "different provider for TLS and crypto")
                provider = lock
            print(f"{arch} {group} {name} checked {count} witnesses")
    if provider:
        try:
            receipt.run_checker("windows/tls_cases", ["verify", arch],
                                [provider, (WINDOWS / "tls.c").read_bytes(), (WINDOWS / "tls.h").read_bytes(),
                                 (directory / TLS_REPORT).read_bytes()])
        except ValueError as error:
            raise ValueError("wrong TLS trace binding") from error
    if operator:
        receipt.run_checker(approval.CHECKER, ["marker"],
                            [(directory / approval.MARKER).read_bytes(), receipt.encoded(records)])
        print(f"{arch} {group} verified {len(records)} independent operator approvals")


def source_claims(name, archive, inputs):
    """Pass the reviewed bytes and, for console releases, the independent machine inputs."""
    raw = archive.read(name + ".ofuda")
    files = [raw, archive.read("subject.json")]
    if name in CONSOLE:
        kind = "console"
        receipt.check_seals(name, approval.parse(raw))
        files.extend((archive.read(name + ".exe"), (inputs / (name + ".exe")).read_bytes(),
                      (inputs / (name + ".ofuda")).read_bytes()))
    else:
        kind = "provider" if name in PROVIDER else "service"
    return json.loads(receipt.run_checker("windows/qualification", ["source", kind], files))


def qualification_inputs(root, run, unsigned, operator):
    manifests, sources, origins, readers = {}, {}, {}, {}
    for arch in receipt.MACHINES:
        sources[arch] = {}
        for group in ("inputs", "reader", *GROUPS):
            directory = root / group / arch
            identity = {"unsigned": True} if unsigned else receipt.verify_inputs(directory, arch, *run)
            if not unsigned:
                manifests[f"{group}/{arch}"] = identity["manifest_sha256"]
            if group in ("inputs", "reader"):
                (origins if group == "inputs" else readers)[arch] = identity
                continue
            check_group(directory, arch, group, signed=not unsigned, operator=operator)
            for name in sorted(GROUPS[group]):
                with zipfile.ZipFile(directory / (name + ".zip")) as archive:
                    sources[arch][name] = source_claims(name, archive, root / "inputs" / arch)
    return manifests, sources, origins, readers


def review_packet(args):
    """Supply the packet checker only subjects from verified fixture archives."""
    subjects, payloads = {}, []
    for group, directory in (("reviewed", args.reviewed), ("provider", args.provider)):
        check_group(directory, args.arch, group, signed=False)
        for name in sorted(GROUPS[group]):
            with zipfile.ZipFile(directory / (name + ".zip")) as archive:
                raw = archive.read(name + ".ofuda")
                check_release(archive, args.arch, name)
                subjects[name] = archive.read("subject.json")
                payloads.extend((subjects[name], raw))
    request = receipt.encoded(dict(root=Path(__file__).resolve().parents[3].as_posix(),
                                   archives={k: i for i, k in enumerate(subjects)},
                                   directory=(args.export or args.check).as_posix(),
                                   action="export" if args.export else "check"))
    receipt.run_checker(receipt.CHECKER, ["packet"], [request, *payloads])
    if args.export:
        print(f"Prepared {len(subjects)} Windows specification reviews in {args.export}")
    else:
        inputs = approval.operator_inputs()
        for name in sorted(subjects):
            approval.record(name, subjects[name], inputs)
        print(f"Independent signature thresholds met for {len(subjects)} Windows specifications")
    print("Offline preflight only. Production requires native policy verification and attestation.")


def packet_cli(argv):
    parser = argparse.ArgumentParser(description="Prepare or check the offline Windows specification packet.")
    parser.add_argument("arch", choices=receipt.MACHINES)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", type=Path, help="write a new directory of review subjects and specifications")
    mode.add_argument("--check", type=Path, help="compare the packet and require independent operator approval")
    try:
        review_packet(parser.parse_args(argv))
    except (KeyError, OSError, ValueError, zipfile.BadZipFile) as error:
        parser.exit(1, f"Windows review preflight failed: {error}\n")


if __name__ == "__main__":
    if sys.argv[1:2] == ["packet"]:
        sys.exit(packet_cli(sys.argv[2:]))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=receipt.MACHINES)
    parser.add_argument("group", choices=GROUPS)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--operator-env", action="store_true", help="require attested, independently approved releases")
    receipt.add_producer_arguments(parser)
    args = parser.parse_args()
    receipt.check_producer_arguments(parser, args)
    if not args.unsigned:
        receipt.verify_inputs(args.inputs, args.arch, args.run_id, args.attempt, args.commit)
    check_group(args.inputs, args.arch, args.group, signed=not args.unsigned, operator=args.operator_env)
