"""Bind all Windows proof inputs to a GitHub-hosted run of the release workflow."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from itertools import chain

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_binding import encoded, run_checker


REPO = "soramitsu/makoto"
REF = "refs/heads/master"
WORKFLOW = f"{REPO}/.github/workflows/kamotsu-package-tests.yml@{REF}"
RUNNERS = {"x86_64": "X64", "aarch64": "ARM64"}
MANIFEST = "provenance.json"
CHECKER = "windows/build_identity"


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


def _run(run_id, attempt, commit):
    return dict(run_id=str(run_id), attempt=str(attempt), commit=commit)


def identity(arch, run_id, attempt, commit):
    request = dict(arch=arch, **_run(run_id, attempt, commit))
    return json.loads(run_checker(CHECKER, ["identity"], [encoded(request)]))


def manifest(directory, build):
    files = []
    for path in directory.iterdir():
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"unexpected entry in Windows inputs: {path.name}")
        if path.name != MANIFEST:
            files.append(path)
    request = encoded(dict(build=build, files=[p.name for p in files]))
    return run_checker(CHECKER, ["manifest"], chain([request], (p.read_bytes() for p in files)))


def create(directory, arch):
    env = os.environ
    keys = ("GITHUB_WORKFLOW_REF", "GITHUB_EVENT_NAME", "RUNNER_ENVIRONMENT", "RUNNER_OS", "RUNNER_ARCH")
    request = dict(arch=arch, environment={k: env[k] for k in keys},
                   **_run(env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"], env["GITHUB_SHA"]))
    build = json.loads(run_checker(CHECKER, ["producer"], [encoded(request)]))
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
    request = encoded(dict(name=path.name, path=str(path.resolve()), **_run(run_id, attempt, commit)))
    command = json.loads(run_checker(CHECKER, ["command"], [request, path.read_bytes(), body]))
    # Only the fresh response is an input to the native subject and run checks.
    verified = subprocess.check_output(command)
    return run_checker(CHECKER, ["check"], [request, body, verified]).decode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["create"])
    parser.add_argument("arch", choices=RUNNERS)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    create(args.directory, args.arch)
