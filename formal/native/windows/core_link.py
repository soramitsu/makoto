"""Bind proof-admitted canonical Core to the terms used in PE entry theorems."""

import json
import os
from pathlib import Path
import subprocess
import sys

import receipt

sys.path.append(str(Path(__file__).resolve().parents[1]))
from core_binding import encoded, run_checker


DIAGNOSTICS = ("octet", "pair", "workspace")
WRITERS = ("mask", "codec", "ledger", "fill", "search", "divrem", "transfer")
FIXTURES = DIAGNOSTICS + WRITERS
DECODERS = ("CoreJson", "CoreBytes", "DecodeCommon")


def project(raw, fragment):
    """Pass only canonical Core bytes, accepting emit-core's single final LF."""
    program = json.loads(raw)
    canonical = json.dumps(program, ensure_ascii=False, allow_nan=False,
                           sort_keys=True, separators=(",", ":")).encode()
    if raw.removesuffix(b"\n") != canonical:
        raise ValueError("unsupported Core encoding")
    return run_checker("windows/projection", [], [fragment, canonical]).decode()


def source_program(raw):
    return project(raw, b"reader")


def writer_program(raw):
    return project(raw, b"writer")


def release_modules(writers, *, programs=True):
    model = "Writer" if writers else "Source"
    common = (*DECODERS, "Decode" + model, "CoreRefinement", model + "Refinement", "Sealed", "Interfaces")
    return (*common, model + "Contracts", model + "Correct") if programs else common


def theorems(writers):
    return {name: name + "_core" for name in (WRITERS if writers else DIAGNOSTICS)}


def release_theorems(writers):
    return {name: name + "_release" for name in theorems(writers)}


def contract_theorems(writers):
    return {name: name + "_certified" for name in theorems(writers)}


def file_rows(files):
    return [[path, data.hex()] for path, data in files.items()]


def spec_literal(files):
    request = encoded(dict(mode="spec", files=file_rows(files)))
    return run_checker("windows/core_sources", [], [request]).decode()


def tree(value):
    # Keep insertion order. The candidate's full serialization must equal the
    # original Core bytes, including the order of object members.
    raw = json.dumps(value, separators=(",", ":"), allow_nan=False).encode()
    return run_checker("windows/core_sources", [], [encoded(dict(mode="tree")), raw]).decode()


def proof_source(mode, name, raw):
    here = Path(__file__).resolve().parent / "core_sources"
    files = file_rows(receipt.specifications(name))
    request = encoded(dict(mode=mode, name=name, files=files))
    inputs = [request, raw, (here / "Contract.lean.in").read_bytes()]
    if mode == "release":
        inputs.append((here / "Release.lean.in").read_bytes())
    return run_checker("windows/core_sources", [], inputs).decode()


def contract_proof(name, raw):
    return proof_source("contract", name, raw)


def release_proof(name, raw):
    return proof_source("release", name, raw)


def export(makotoc, directory, entries):
    """Run the checked frontend with no witness cache and archive its exact Core."""
    root = directory / "core"
    root.mkdir()
    here = Path(__file__).resolve().parent
    for name in FIXTURES:
        package = (here / "fixtures" if name in DIAGNOSTICS else here.parents[2] / "examples") / name
        result = subprocess.run([makotoc.resolve(), "emit-core", package], cwd=package,
                                env=dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off"),
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, check=True)
        raw = result.stdout.removesuffix(b"\n")
        if receipt.digest("core", raw) != entries[name]["core"]:
            raise ValueError(f"emitted Core differs from the Windows release for {name}")
        (root / f"{name}.json").write_bytes(raw)


def read_core(directory, entries, name):
    path = directory / "core" / f"{name}.json"
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or invalid Core for {name}")
    raw = path.read_bytes()
    if receipt.digest("core", raw) != entries[name]["core"]:
        raise ValueError(f"wrong Windows Core digest for {name}")
    return raw


def programs(directory, entries, *, writers=False):
    root = directory / "core"
    if (root.is_symlink() or not root.is_dir()
            or {p.name for p in root.iterdir()} != {name + ".json" for name in FIXTURES}):
        raise ValueError("wrong Windows Core inventory")
    model = "Writer" if writers else "Source"
    translate = writer_program if writers else source_program
    lines = ["import Core" + model, "", "open Windows", ""]
    for name in theorems(writers):
        term = translate(read_core(directory, entries, name))
        lines.append(f"def {name}Source : {model}.Program := {term}\n")
    return "\n".join(lines)
