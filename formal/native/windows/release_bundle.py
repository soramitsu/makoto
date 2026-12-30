"""Collect reproducible releases and check their authenticated Windows exports.

These archives are separate from the unreviewed console refinement inputs.
The producer has already run Kamotsu verify twice. A manifest signature
authenticates the producing workflow, never a specification reviewer's key.
"""
import argparse
import hashlib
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
    """Publish one canonical ZIP without overwriting an earlier release."""
    destination.mkdir(parents=True, exist_ok=True)
    target = destination / (package.name + ".zip")
    subject, signatures = review if review is not None else (b"", None)
    request = receipt.encoded(dict(package=package.as_posix(), generation=generation.as_posix(),
                                   destination=target.as_posix(), provider=provider is not None,
                                   signatures=signatures.as_posix() if signatures is not None else "",
                                   unix=sys.platform != "win32"))
    # Preserve the existing verifier record, including its JSON whitespace.
    record = json.dumps(verdict, sort_keys=True).encode()
    if receipt.run_checker("windows/bundle_zip", [], [request, record, subject, provider or b""]) != b"ok":
        raise ValueError(f"Windows archive production failed for {package.name}")


def checked_members(archive):
    """Require native decoding and the independent ZIP reader to agree in order."""
    stream = archive.fp
    position = stream.tell()
    try:
        stream.seek(0)
        raw = stream.read()
    finally:
        stream.seek(position)
    manifest = json.loads(receipt.run_checker("windows/bundle_reader", [], [raw]))
    members = {}
    for item, (name, length, pin) in zip(archive.infolist(), manifest, strict=True):
        # Read by central directory index. Looking up by name would hide a
        # repeated entry. The native reader independently checks both headers.
        data = archive.read(item)
        require(item.filename == name and name not in members and len(data) == length and
                hashlib.sha256(data).hexdigest() == pin, "mismatched or duplicated Windows ZIP member")
        members[name] = data
    return members


def verified_release(archive, arch, name):
    members = checked_members(archive)
    fixture = approval.fixture(name in PROVIDER)
    request = receipt.encoded(dict(name=name, arch=arch, fixture=fixture, files=list(members)))
    count = int(receipt.run_checker(approval.CHECKER, ["bundle"], [request, *members.values()]))
    policy = REVIEWS / "policies" / (approval.policy_name(name) + ".toml")
    signature = fixture["approvals"][name]["signature"]
    approval.check_signatures(members["subject.json"], policy.read_text(encoding="utf-8"),
                              {fixture["reviewer"]: signature}, operator=False)
    return count, members


def check_release(archive, arch, name):
    return verified_release(archive, arch, name)[0]


def check_group(directory, arch, group, *, signed, operator=False):
    request = receipt.encoded(dict(group=group, signed=signed, operator=operator))
    names = json.loads(receipt.run_checker(approval.CHECKER, ["inventory"], [request],
                                           trailing=[directory.as_posix()]))
    records, releases = {}, {}
    inputs = approval.operator_inputs() if operator else None
    provider = None
    for name in names:
        with zipfile.ZipFile(directory / (name + ".zip")) as archive:
            count, members = verified_release(archive, arch, name)
            releases[name] = members["subject.json"], members[name + ".ofuda"]
            if operator:
                records[name] = approval.record(name, members["subject.json"], inputs)
            if group == "provider":
                lock = members["provider.lock"]
                if provider is not None:
                    try:
                        receipt.run_checker("windows/comparison", ["source"], [provider, lock])
                    except ValueError as error:
                        raise ValueError("different provider for TLS and crypto") from error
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
    return releases


def source_claims(name, archive, inputs):
    """Pass the reviewed bytes and, for console releases, the independent machine inputs."""
    members = checked_members(archive)
    raw = members[name + ".ofuda"]
    files = [raw, members["subject.json"]]
    if name in CONSOLE:
        kind = "console"
        receipt.check_seals(name, approval.parse(raw))
        files.extend((members[name + ".exe"], (inputs / (name + ".exe")).read_bytes(),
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
        checked = check_group(directory, args.arch, group, signed=False)
        for name in sorted(GROUPS[group]):
            subjects[name], raw = checked[name]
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
