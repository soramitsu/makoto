"""Bind the PE, Windows verifier record and fresh Core executions."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
from subprocess import run as interpret
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_binding import checker_path, encoded, run_checker

CHECKER = "windows/receipt_checks"
IDENTITY = "windows/build_identity"
MANIFEST = "provenance.json"
REPO = "soramitsu/makoto"
MACHINES = {"x86_64": 0x8664, "aarch64": 0xAA64}


# Policy::strict().digest() in crates/ofuda/src/policy.rs. The Windows
# producer invokes verify without a policy override.
STRICT = "sha256:37b61be0d482d345f92f605e690ad569cf78815ed53b0e6cf77d3f53f81d32cc"


def digest(kind: str, data: bytes) -> str:
    """Independent framing used by the operator and release fixtures."""
    return "sha256:" + hashlib.sha256(b"makoto." + kind.encode() + b".v1\0" + data).hexdigest()


def parse_image(image, arch):
    """Return the file-backed sections and ordered loader slots proposed to Lean."""
    return json.loads(run_checker("windows/pe_reader", [arch], [image]))


def specifications(name):
    """Read the exact text passed to the console contract proofs."""
    here = Path(__file__).resolve().parent
    parent = here / "fixtures" if name in ("octet", "pair", "workspace", "escape") else here.parents[2] / "examples"
    try:
        request = run_checker("windows/core_links", ["request", name], [], trailing=[parent / name])
    except ValueError as exc:
        raise ValueError(f"missing or invalid specification files for {name}") from exc
    return {path: bytes.fromhex(data) for path, data in json.loads(request)["files"]}


PROJECTION = "windows/projection"
CORE_SOURCES = "windows/core_sources"


def core_plan(writers):
    return json.loads(run_checker(PROJECTION, ["--plan", "writer" if writers else "reader"], []))


def core_links(mode, directory, entries, *, compiler=None, peer=None):
    """Pass only checked tool paths, never archive-selected executables."""
    script = Path(__file__).with_name("core_links") / "links.sh"
    env = os.environ.copy()
    names = ["core_links", "projection"]
    if mode == "check":
        names.extend(["core_sources", "write_sources"])
    for name in names:
        env["MAKOTO_" + name.upper()] = str(checker_path("windows/" + name))
    with tempfile.TemporaryDirectory() as scratch:
        path = Path(scratch) / "entries"
        path.write_bytes(encoded(entries))
        if mode == "export":
            args = [compiler.resolve(), directory, path]
        else:
            prior = Path(scratch) / "peer"
            prior.write_bytes(encoded(None if peer is None else {k: v.hex() for k, v in peer.items()}))
            args = [directory, path, prior]
        result = subprocess.run(["sh", script, mode, *args], env=env, capture_output=True)
        if result.returncode:
            raise ValueError(result.stderr.decode(errors="replace").strip())
        if mode == "check":
            return {k: bytes.fromhex(v) for k, v in json.loads(result.stdout).items()}


def read_core(directory, entries, name):
    return run_checker(PROJECTION, ["--read", name], [encoded(entries)], trailing=[directory / "core"])


def core_programs(directory, entries, *, writers=False):
    args = ["--programs", "writer" if writers else "reader"]
    return run_checker(PROJECTION, args, [encoded(entries)], trailing=[directory / "core"]).decode()


def spec_rows(files):
    return [[path, data.hex()] for path, data in files.items()]


def check_proof_log(stage, name, log):
    request = encoded(dict(mode="transcript", stage=stage, name=name, log=log))
    try:
        run_checker(CORE_SOURCES, [], [request])
    except ValueError as error:
        label = "Core" if stage == "core" else stage
        raise ValueError(f"unexpected {label} proof dependencies for {name}") from error


def proof_source(mode, name, raw):
    here = Path(__file__).with_name("core_sources")
    request = encoded(dict(mode=mode, name=name, files=spec_rows(specifications(name))))
    inputs = [request, raw, (here / "Contract.lean.in").read_bytes()]
    if mode == "release":
        inputs.append((here / "Release.lean.in").read_bytes())
    return run_checker(CORE_SOURCES, [], inputs).decode()


def _check(mode, files, *inputs, **fields):
    # Pass a path -> argument index map. The checker determines record order.
    paths = {name: i for i, name in enumerate(files)}
    request = encoded(dict(paths=paths, **fields))
    return json.loads(run_checker(CHECKER, [mode], [request, *inputs, *files.values()]))


def seal_records(files):
    rows = _check("records", files)
    return rows["sources"], rows["interfaces"]


def check_seals(name, doc):
    _check("seals", specifications(name), encoded(doc))


def bind(name, count, arch, image, raw, verdict, *, controls=False):
    mode = "controls" if controls else "bind"
    core, build = _check(mode, specifications(name), raw, image, name=name, count=count,
                         arch=arch, verdict=verdict)
    return core, build


def reference(kamotsu: Path, package: Path, core: str, data: bytes = b"") -> tuple[bytes, int]:
    # 'run' sends the identity of the program it actually interprets to stderr,
    # leaving stdout untouched. A separate 'check' could observe another snapshot.
    command = [kamotsu.resolve(), "--message-format", "json", "--package", package.resolve(), "run"]
    env = dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off")
    run = interpret(command, env=env, cwd=package, input=data, capture_output=True)
    if not 0 <= run.returncode <= 255:
        raise ValueError(run.stderr.decode("utf-8", "replace"))
    request = encoded(dict(core=core, status=run.returncode))
    run_checker(CHECKER, ["reference"], [request, run.stderr])
    return run.stdout, run.returncode


def add_producer_arguments(parser):
    parser.add_argument("--unsigned", action="store_true", help="explicitly trust a local export without attestation")
    parser.add_argument("--run-id")
    parser.add_argument("--attempt")
    parser.add_argument("--commit")


def check_producer_arguments(parser, args):
    supplied = (args.run_id, args.attempt, args.commit)
    has_flags = any(v is not None for v in supplied)
    if args.inputs is None:
        if args.unsigned or has_flags:
            parser.error("checking producer identity requires --inputs")
    elif (args.unsigned and has_flags) or (not args.unsigned and not all(supplied)):
        parser.error("supply --run-id, --attempt and --commit together, or use --unsigned alone")


def producer_identity(arch, run_id, attempt, commit):
    request = dict(arch=arch, run_id=str(run_id), attempt=str(attempt), commit=commit)
    return json.loads(run_checker(IDENTITY, ["identity"], [encoded(request)]))


def manifest(directory, build):
    return run_checker(IDENTITY, ["directory"], [encoded(build)], trailing=[directory])


def verify_inputs(directory, arch, run_id, attempt, commit):
    build = producer_identity(arch, run_id, attempt, commit)
    digest = verify_attestation(directory / MANIFEST, manifest(directory, build), run_id, attempt, commit)
    return dict(build, manifest_sha256=digest)


def verify_attestation(path, body, run_id, attempt, commit):
    # The native checker requires the exact regenerated bytes before invoking
    # gh and binds its fresh response to the expected run and artifact.
    request = encoded(dict(name=path.name, path=str(path.resolve()), run_id=str(run_id),
                           attempt=str(attempt), commit=commit))
    command = json.loads(run_checker(IDENTITY, ["command"], [request, path.read_bytes(), body]))
    verified = subprocess.check_output(command)
    return run_checker(IDENTITY, ["check"], [request, body, verified]).decode()
