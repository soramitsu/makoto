"""Collect reproducible releases and check their authenticated Windows exports.

These archives are separate from the unreviewed console refinement inputs.
The producer has already run Kamotsu verify twice. A manifest signature
authenticates the producing workflow, never a specification reviewer's key.
"""
import argparse
import json
from pathlib import Path
import re
import zipfile

if __package__:
    from . import provenance, receipt
else:
    import provenance
    import receipt


CONSOLE = {"transfer", "search", "divrem", "mask", "codec", "fill", "ledger", "pair", "octet", "workspace"}
SERVICES = {"files", "gate", "echo"}
PROVIDER = {"crypto", "tls"}
GROUPS = {"reviewed": CONSOLE | SERVICES, "provider": PROVIDER}
REVIEWS = Path(__file__).resolve().parents[3] / "scripts/windows-reviews"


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
    image = archive.read(name + ".exe")
    raw = archive.read(name + ".ofuda")
    result = json.loads(archive.read("verify.json"))
    doc = json.loads(raw)
    target = arch + "-pc-windows-msvc"
    recipe = {"x86_64": "cc-windows-x86_64", "aarch64": "cc-windows-arm64"}[arch]
    recipe += "/1" if name in CONSOLE else "/2" if name in SERVICES else "/3"
    reviewed = name not in PROVIDER
    require(result["outcome"] == "accepted" and result["reviewed"] is reviewed
            and result["ofuda"] == receipt.digest("ofuda", raw)
            and result["artifact"] == doc["artifact"]["digest"] == receipt.digest("artifact", image)
            and doc["artifact"]["size"] == len(image), "verification record differs from release")
    require(doc["package"]["name"] == name and doc["package"]["kind"] == "bin"
            and doc["stage"] == "S0" and doc["codegen"]["target"] == target
            and doc["codegen"]["recipe"]["id"] == recipe and doc["codegen"]["reproducible"] is True
            and doc["package_policy"]["verdict"] == "pass" and doc["assumptions"] == [],
            "unexpected release or policy")
    count = len(doc["obligations"])
    require(count > 0 and doc["summary"] == dict(total=count, proved=count, assumed=0, open=0),
            "incomplete proof coverage")
    files = {name + ".exe", name + ".ofuda", "Kamotsu.lock", "verify.json"}
    require(archive.read("Kamotsu.lock"), "empty lock")
    for goal in doc["obligations"]:
        pin = goal["evidence"]
        require(goal["status"] == "proved" and goal["axioms"] == []
                and re.fullmatch("sha256:[0-9a-f]{64}", pin), "unproved obligation")
        filename = f"{name}.evidence/{pin[7:]}"
        require(receipt.digest("evidence", archive.read(filename)) == pin, "changed evidence")
        files.add(filename)
    if reviewed:
        # The producer checked the threshold and Ed25519 signature against
        # the verifier policy. Require precisely that CI approval on download.
        approvals = json.loads((REVIEWS / "signatures.json").read_bytes())
        expected = approvals["approvals"][name]
        signature = "reviews/" + approvals["reviewer"] + ".sig"
        subject = archive.read("subject.json")
        review = json.loads(subject)
        require(review["package"] == name and review["interfaces"] == doc["interfaces"]
                and review["policy"] == doc["package_policy"]["digest"]
                and review["grants"] == doc["capabilities"]["granted"]
                and receipt.digest("review", subject) == "sha256:" + expected["digest"]
                and archive.read(signature).hex() == expected["signature"], "changed CI approval")
        files.update(["subject.json", signature])
    else:
        files.add("provider.lock")
        provider = receipt.digest("tool", archive.read("provider.lock"))
        require(doc["runtime"]["components"][-1] == dict(id="windows-static-crypto/1", digest=provider),
                "changed provider inventory")
    require(sorted(files) == sorted(archive.namelist()), "unexpected or duplicated archive entries")
    return count


def check_group(directory, arch, group, *, signed):
    expected = {name + ".zip" for name in GROUPS[group]}
    if signed:
        expected.add(provenance.MANIFEST)
    require({f.name for f in directory.iterdir()} == expected, "wrong release inventory")
    for name in sorted(GROUPS[group]):
        with zipfile.ZipFile(directory / (name + ".zip")) as archive:
            count = check_release(archive, arch, name)
            print(f"{arch} {group} {name} checked {count} witnesses")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=provenance.RUNNERS)
    parser.add_argument("group", choices=GROUPS)
    parser.add_argument("--inputs", type=Path, required=True)
    provenance.add_arguments(parser)
    args = parser.parse_args()
    provenance.check_arguments(parser, args)
    if not args.unsigned:
        provenance.verify(args.inputs, args.arch, args.run_id, args.attempt, args.commit)
    check_group(args.inputs, args.arch, args.group, signed=not args.unsigned)
