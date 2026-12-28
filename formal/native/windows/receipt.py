"""Bind the PE, Windows verifier record and fresh Core executions."""

import hashlib
import json
import os
from pathlib import Path
from subprocess import run as interpret
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_binding import encoded, run_checker

CHECKER = "windows/receipt_checks"


# Policy::strict().digest() in crates/ofuda/src/policy.rs. The Windows
# producer invokes verify without a policy override.
STRICT = "sha256:37b61be0d482d345f92f605e690ad569cf78815ed53b0e6cf77d3f53f81d32cc"


def digest(kind: str, data: bytes) -> str:
    """Independent framing used by the operator and release fixtures."""
    return "sha256:" + hashlib.sha256(b"makoto." + kind.encode() + b".v1\0" + data).hexdigest()


def specifications(name):
    """Read the exact text passed to the console contract proofs."""
    here = Path(__file__).resolve().parent
    parent = here / "fixtures" if name in ("octet", "pair", "workspace", "escape") else here.parents[2] / "examples"
    files = sorted((parent / name / "src").glob("*.spec.mkt"))
    if not files or any(p.is_symlink() or not p.is_file() for p in files):
        raise ValueError(f"missing or invalid specification files for {name}")
    return {"src/" + p.name: p.read_bytes() for p in files}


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


def bind(name, count, arch, image, raw, verdict):
    core, build = _check("bind", specifications(name), raw, image, name=name, count=count,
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
