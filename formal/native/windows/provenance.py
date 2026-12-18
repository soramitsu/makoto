"""Bind all Windows proof inputs to a GitHub-hosted run of the release workflow."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


REPO = "soramitsu/makoto"
REF = "refs/heads/master"
WORKFLOW = f"{REPO}/.github/workflows/kamotsu-package-tests.yml@{REF}"
RUNNERS = {"x86_64": "X64", "aarch64": "ARM64"}
MANIFEST = "provenance.json"


def add_arguments(parser):
    parser.add_argument("--unsigned", action="store_true", help="explicitly trust a local export without attestation")
    parser.add_argument("--run-id")
    parser.add_argument("--attempt")
    parser.add_argument("--commit")


def check_arguments(parser, args):
    supplied = [args.run_id, args.attempt, args.commit]
    if args.inputs is None:
        if args.unsigned or any(v is not None for v in supplied):
            parser.error("checking producer identity requires --inputs")
    elif (args.unsigned and any(v is not None for v in supplied)) or (not args.unsigned and not all(supplied)):
        parser.error("supply --run-id, --attempt and --commit together, or use --unsigned alone")


def identity(arch, run_id, attempt, commit):
    # GitHub supplies the full Git object ID (SHA-1 or SHA-256).
    if (arch not in RUNNERS or not re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", commit)
            or not all(re.fullmatch("[1-9][0-9]*", str(v)) for v in (run_id, attempt))):
        raise ValueError("invalid Windows build identity")
    return dict(repository=REPO, arch=arch, run_id=str(run_id), attempt=str(attempt), commit=commit)


def manifest(directory, build):
    files = {}
    for path in directory.iterdir():
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"unexpected entry in Windows inputs: {path.name}")
        if path.name != MANIFEST:
            files[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    if not files:
        raise ValueError("empty Windows inputs")
    record = dict(schema="makoto.windows.inputs.v1", **build, sha256=files)
    return json.dumps(record, sort_keys=True, separators=(",", ":")).encode()


def create(directory, arch):
    env = os.environ
    if (env["GITHUB_WORKFLOW_REF"] != WORKFLOW or env["GITHUB_EVENT_NAME"] not in ("push", "workflow_dispatch")
            or env["RUNNER_ENVIRONMENT"] != "github-hosted" or env["RUNNER_OS"] != "Windows"
            or env["RUNNER_ARCH"] != RUNNERS[arch]):
        raise ValueError("unexpected Windows producer")
    build = identity(arch, env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"], env["GITHUB_SHA"])
    body = manifest(directory, build)
    with (directory / MANIFEST).open("xb") as output:
        output.write(body)


def verify(directory, arch, run_id, attempt, commit):
    """Authenticate the caller's expected build. Never accept a saved verification log."""
    build = identity(arch, run_id, attempt, commit)
    path = directory / MANIFEST
    body = manifest(directory, build)
    digest = verify_attestation(path, body, run_id, attempt, commit)
    return dict(build, manifest_sha256=digest)


def verify_attestation(path, body, run_id, attempt, commit):
    """Require the exact regenerated file from the specified hosted workflow invocation."""
    if path.read_bytes() != body:
        raise ValueError("Windows inputs or build identity differ from the attestation manifest")
    command = [
        "gh", "attestation", "verify", path.resolve(), "--hostname", "github.com", "--repo", REPO,
        "--cert-identity", f"https://github.com/{WORKFLOW}", "--deny-self-hosted-runners",
        "--source-ref", REF, "--source-digest", commit, "--signer-digest", commit,
        "--predicate-type", "https://slsa.dev/provenance/v1", "--format", "json",
    ]
    results = json.loads(subprocess.check_output(command))
    # Check the run on the OIDC-backed certificate. The workflow controls
    # the predicate's invocation ID and cannot use it to establish identity.
    invocation = f"https://github.com/{REPO}/actions/runs/{run_id}/attempts/{attempt}"
    digest = hashlib.sha256(body).hexdigest()
    for item in results:
        verified = item["verificationResult"]
        cert = verified["signature"]["certificate"]
        if (cert["runInvocationURI"] == invocation and cert["buildTrigger"] in ("push", "workflow_dispatch")
                and verified["statement"]["subject"] == [dict(name=path.name, digest=dict(sha256=digest))]):
            return digest
    raise ValueError("no verified Windows attestation for this run and subject")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["create"])
    parser.add_argument("arch", choices=RUNNERS)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    create(args.directory, args.arch)
