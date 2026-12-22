"""Collect reproducible releases and check their authenticated Windows exports.

These archives are separate from the unreviewed console refinement inputs.
The producer has already run Kamotsu verify twice. A manifest signature
authenticates the producing workflow, never a specification reviewer's key.
"""
import argparse
import json
from pathlib import Path
import re
import tomllib
import zipfile

if __package__:
    from . import approval, provenance, receipt, tls_trace
else:
    import approval
    import provenance
    import receipt
    import tls_trace


CONSOLE = {"transfer", "search", "divrem", "mask", "codec", "fill", "ledger", "pair", "octet", "workspace"}
SERVICES = {"files", "gate", "echo"}
PROVIDER = {"crypto", "tls"}
GROUPS = {"reviewed": CONSOLE | SERVICES, "provider": PROVIDER}
COUNTS = {"transfer": 28, "search": 53, "divrem": 42, "mask": 11, "codec": 52,
          "fill": 54, "ledger": 77, "octet": 11, "workspace": 80, "pair": 20,
          "gate": 8, "files": 16, "echo": 233, "crypto": 43, "tls": 119}
REVIEWS = approval.REVIEWS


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


def check_lock(raw, doc):
    lock = tomllib.loads(raw.decode("utf-8"))
    chain = doc["toolchain"]
    # Lock format 1 records the compiler version under makoto. The Ofuda
    # uses the selected source language there, including 0.2.0.
    fields = ("build", "kernel", "prelude", "proof_library", "portfolio", "ukehi_rules", "saniwa_profile")
    require(type(lock["lock"]) is int and lock["lock"] == 1 and lock["toolchain"] ==
            {"makoto": "0.1.0", **{k: chain[k] for k in fields}}, "wrong locked toolchain")
    goals = doc["obligations"]
    expected = {row["id"]: row["goal"] for row in goals}
    require(len(lock["obligation"]) == len(expected) == len(goals)
            and {o["id"]: o["goal"] for o in lock["obligation"]} == expected
            and all(o["proof"] == "portfolio/" + chain["portfolio"] for o in lock["obligation"]),
            "locked obligations differ from release")


def check_review(archive, name, doc):
    data = approval.fixture(name in PROVIDER)
    expected = data["approvals"][name]
    signature = "reviews/" + data["reviewer"] + ".sig"
    subject = archive.read("subject.json")
    review = approval.parse(subject)
    require(review["schema"] == "makoto.specification-review.v1" and review["kind"] == "bin"
            and review["package"] == name and review["interfaces"] == doc["interfaces"]
            and review["policy"] == doc["package_policy"]["digest"]
            and review["language"] == doc["toolchain"]["makoto"] and review["edition"] == doc["edition"]
            and review["grants"] == doc["capabilities"]["granted"]
            and receipt.digest("review", subject) == "sha256:" + expected["digest"]
            and archive.read(signature).hex() == expected["signature"], "changed CI approval")
    policy = REVIEWS / "policies" / (approval.policy_name(name) + ".toml")
    approval.check_signatures(subject, policy.read_text(encoding="utf-8"),
                              {data["reviewer"]: expected["signature"]}, operator=False)
    return {"subject.json", signature}


def check_release(archive, arch, name):
    image = archive.read(name + ".exe")
    raw = archive.read(name + ".ofuda")
    result = approval.parse(archive.read("verify.json"))
    doc = approval.parse(raw)
    target = arch + "-pc-windows-msvc"
    recipe = {"x86_64": "cc-windows-x86_64", "aarch64": "cc-windows-arm64"}[arch]
    recipe += "/1" if name in CONSOLE else "/2" if name in SERVICES else "/3"
    require(result["outcome"] == "accepted" and result["reviewed"] is True
            and result["kind"] == "verify" and result["schema"] == "makoto.kamotsu.message.v0"
            and result["ofuda"] == receipt.digest("ofuda", raw)
            and result["artifact"] == doc["artifact"]["digest"] == receipt.digest("artifact", image)
            and type(doc["artifact"]["size"]) is int and doc["artifact"]["size"] == len(image),
            "verification record differs from release")
    require(doc["package"]["name"] == name and doc["package"]["kind"] == "bin"
            and doc["stage"] == "S0" and doc["codegen"]["target"] == target
            and doc["codegen"]["evidence_kind"] == "trusted-native-rebuild"
            and doc["entry_points"] == ["main::main"]
            and doc["codegen"]["recipe"]["id"] == recipe and doc["codegen"]["reproducible"] is True
            and doc["package_policy"]["verdict"] == "pass" and doc["assumptions"] == [],
            "unexpected release or policy")
    count = len(doc["obligations"])
    require(count == COUNTS[name] and doc["summary"] == dict(total=count, proved=count, assumed=0, open=0)
            and all(type(value) is int for value in doc["summary"].values()),
            "incomplete proof coverage")
    files = {name + ".exe", name + ".ofuda", "Kamotsu.lock", "verify.json"}
    check_lock(archive.read("Kamotsu.lock"), doc)
    for goal in doc["obligations"]:
        pin = goal["evidence"]
        require(goal["status"] == "proved" and goal["axioms"] == []
                and re.fullmatch("sha256:[0-9a-f]{64}", pin), "unproved obligation")
        filename = f"{name}.evidence/{pin[7:]}"
        require(receipt.digest("evidence", archive.read(filename)) == pin, "changed evidence")
        files.add(filename)
    files.update(check_review(archive, name, doc))
    if name in PROVIDER:
        files.add("provider.lock")
        provider = receipt.digest("tool", archive.read("provider.lock"))
        require(doc["runtime"]["components"][-1] == dict(id="windows-static-crypto/1", digest=provider),
                "changed provider inventory")
    require(sorted(files) == sorted(archive.namelist()), "unexpected or duplicated archive entries")
    return count


def check_group(directory, arch, group, *, signed, operator=False):
    expected = {name + ".zip" for name in GROUPS[group]}
    if group == "provider":
        expected.add(tls_trace.REPORT)
    if operator:
        require(signed, "operator approval requires attested archives")
        expected.add(approval.MARKER)
    if signed:
        expected.add(provenance.MANIFEST)
    require({f.name for f in directory.iterdir()} == expected, "wrong release inventory")
    records = {}
    inputs = approval.operator_inputs() if operator else None
    provider = None
    for name in sorted(GROUPS[group]):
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
        report = approval.parse((directory / tls_trace.REPORT).read_bytes())
        require(report == tls_trace.report(arch, provider, report["traces"]), "wrong TLS trace binding")
    if operator:
        marker = approval.parse((directory / approval.MARKER).read_bytes())
        require(json.dumps(marker, sort_keys=True) == json.dumps(records, sort_keys=True),
                "operator review differs from approved export")
        print(f"{arch} {group} verified {len(records)} independent operator approvals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=provenance.RUNNERS)
    parser.add_argument("group", choices=GROUPS)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--operator-env", action="store_true", help="require attested, independently approved releases")
    provenance.add_arguments(parser)
    args = parser.parse_args()
    provenance.check_arguments(parser, args)
    if not args.unsigned:
        provenance.verify(args.inputs, args.arch, args.run_id, args.attempt, args.commit)
    check_group(args.inputs, args.arch, args.group, signed=not args.unsigned, operator=args.operator_env)
