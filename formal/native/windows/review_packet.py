"""Prepare Windows specification reviews or preflight independent signatures offline.

Use local, unpromoted reviewed and provider exports from the native gates.
This compares the fixture archives and exact specifications. It does not
authenticate a producer, run Kamotsu or authorize a release.
"""

import argparse
import json
from pathlib import Path
import runpy
import sys
import tempfile
import zipfile

if __package__:
    from . import approval, provenance, receipt, release_bundle
else:
    import approval
    import provenance
    import receipt
    import release_bundle


SCRIPTS = Path(__file__).resolve().parents[3] / "scripts"


def specifications():
    """Use the gate's own generated files contract and echo's linked net interface."""
    result = {name: receipt.specifications(name) for name in release_bundle.CONSOLE}
    original = sys.path[:]
    try:
        sys.path.insert(0, str(SCRIPTS))
        prepare = runpy.run_path(str(SCRIPTS / "check-windows-services.py"))["prepare"]
    finally:
        sys.path[:] = original
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        prepare(root)
        for name in release_bundle.SERVICES | release_bundle.PROVIDER:
            package = SCRIPTS / "windows-crypto" / name if name in release_bundle.PROVIDER else root / name
            packages = [package, root / "net"] if name == "echo" else [package]
            files = {}
            for directory in packages:
                for path in directory.glob("src/*.spec.mkt"):
                    key = "src/" + path.name
                    if key in files or path.is_symlink() or not path.is_file():
                        raise ValueError(f"invalid or duplicate specification for {name}")
                    files[key] = path.read_bytes()
            result[name] = files
    return result


def entry(name, subject, doc, files):
    # All current subjects, including echo and its linked lines module,
    # seal interfaces without cross-module references in their spec files.
    sources, interfaces = receipt.seal_records(files)
    released = [s for s in doc["sources"]["files"] if s["role"] == "spec" or s["path"].endswith(".spec.mkt")]
    review = approval.parse(subject)
    if (not sources or sources != released or review["package"] != name or review["edition"] != "2027"
            or review["interfaces"] != interfaces or doc["interfaces"] != interfaces):
        raise ValueError(f"specifications differ from the sealed review for {name}")
    return dict(digest=receipt.digest("review", subject), policy=approval.policy_name(name),
                specifications={row["path"]: row["digest"] for row in sources})


def collect(arch, reviewed, provider):
    """Generate only paths chosen by the local gate. Never unpack ZIP member names."""
    specs = specifications()
    entries, packet = {}, {}
    for group, root in (("reviewed", reviewed), ("provider", provider)):
        release_bundle.check_group(root, arch, group, signed=False)
        for name in sorted(release_bundle.GROUPS[group]):
            with zipfile.ZipFile(root / (name + ".zip")) as archive:
                doc = approval.parse(archive.read(name + ".ofuda"))
                # Recheck the subject against its pinned approval on this open archive.
                release_bundle.check_review(archive, name, doc)
                subject = archive.read("subject.json")
            entries[name] = entry(name, subject, doc, specs[name])
            packet[f"{name}/subject.json"] = subject
            packet.update({f"{name}/{path}": data for path, data in specs[name].items()})
    if entries.keys() != release_bundle.COUNTS.keys():
        raise ValueError("incomplete Windows review inventory")
    # Specification approvals are independent of the target architecture.
    index = dict(schema="makoto.windows.review-packet.v1", packages=entries)
    packet["index.json"] = (json.dumps(index, sort_keys=True, indent=2) + "\n").encode()
    return packet


def export(directory, packet):
    directory.mkdir(parents=True)
    for path, data in packet.items():
        target = directory / path
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as output:
            output.write(data)


def compare(directory, packet):
    """Reject additions too, including any purported verifier policies or signatures."""
    tree = {}
    for path in packet:
        parent = directory
        for part in path.split("/"):
            tree.setdefault(parent, set()).add(part)
            parent /= part
    for parent, names in tree.items():
        if (parent.is_symlink() or not parent.is_dir()
                or {p.name for p in parent.iterdir()} != names):
            raise ValueError("wrong review packet inventory")
    for path, data in packet.items():
        item = directory / path
        if item.is_symlink() or not item.is_file() or item.read_bytes() != data:
            raise ValueError(f"review packet differs at {path}")


def check(directory, packet):
    compare(directory, packet)
    inputs = approval.operator_inputs()
    for name in sorted(release_bundle.COUNTS):
        approval.record(name, packet[f"{name}/subject.json"], inputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=provenance.RUNNERS)
    parser.add_argument("--reviewed", type=Path, required=True)
    parser.add_argument("--provider", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", type=Path, help="write the subjects and specifications to a new directory")
    mode.add_argument("--check", type=Path, help="compare the packet and require external MAKOTO_WINDOWS_POLICIES "
                                               "and MAKOTO_WINDOWS_SIGNATURES")
    args = parser.parse_args()
    try:
        packet = collect(args.arch, args.reviewed, args.provider)
        count = len(release_bundle.COUNTS)
        if args.export:
            export(args.export, packet)
            print(f"Prepared {count} Windows specification reviews in {args.export}")
        else:
            check(args.check, packet)
            print(f"Independent signature thresholds met for {count} Windows specifications")
        print("Offline preflight only. Production requires native policy verification and attestation.")
    except (KeyError, OSError, ValueError, zipfile.BadZipFile) as error:
        parser.exit(1, f"Windows review preflight failed: {error}\n")


if __name__ == "__main__":
    main()
