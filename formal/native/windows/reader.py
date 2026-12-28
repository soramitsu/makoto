"""Check a Windows byte-reader translation without a fixture-specific entry proof."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import approval
import core_link
import pe
import provenance
import receipt
import refine
from core_binding import encoded, run_checker


PRELUDE = refine.PRELUDE + "open Windows.Source.Reader\n"
MODEL = (*refine.MODEL, *core_link.DECODERS, "CoreSource", "DecodeSource",
         "CoreRefinement", "SourceRefinement", "Reader")
REGRESSION_BRANCHES = {(), (125,)}

CONTROLS = """import ReaderInput
""" + PRELUDE + """
-- The escape byte requires another event. EOF and a supplied byte are distinct.
example : sample source program 1 [125] false = false := by decide +kernel
example : sample source program 2 [125] true = false := by decide +kernel
example : block source program 2 [] 125 1 = false := by decide +kernel
example : sample source none 2 [125, 0] true = false := by decide +kernel
"""


def declarations(arch, image, raw, bound):
    pe.parse(image, arch)
    term = core_link.source_program(raw)
    return refine.entry_source("reader", arch=arch, image=image.hex(), core=raw.hex(),
                               term=term, tree=core_link.tree(json.loads(raw)), bound=bound)


def proofs(paths, bound):
    """Build the candidate range proofs. Lean checks the coverage and every leaf."""
    request = dict(paths=paths, bound=bound, prelude=PRELUDE, block_size=refine.BLOCK_SIZE)
    modules = json.loads(run_checker("windows/reader_plans", [], [encoded(request)]))
    return modules["parts"], modules["proof"]


def replay(directory, arch, image, raw, bound, jobs, controls=False):
    code = declarations(arch, image, raw, bound)
    refine.prepare_toolchain(directory)
    for module in MODEL:
        if refine.compile_module(directory, module, refine.module_path(module).read_text(encoding="utf-8")):
            raise ValueError(f"unexpected output from {module}")
    log = refine.compile_module(directory, "ReaderInput", code)
    if len(log) != 2 or log[0] != refine.axioms("projected"):
        raise ValueError(f"unexpected reader dependencies or plan: {log}")
    branches = json.loads(log[1])
    parts, conclusion = proofs(branches, bound)
    if controls and refine.compile_module(directory, "ReaderControls", CONTROLS):
        raise ValueError("unexpected reader controls output")

    def check(name):
        if refine.compile_module(directory, name.capitalize(), parts[name]) != [refine.axioms(name)]:
            raise ValueError(f"unexpected reader proof dependencies for {name}")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i, _ in enumerate(pool.map(check, parts), 1):
            if i % 8 == 0:
                print(f"{arch} checked {i}/{len(parts)} reader batches", flush=True)
    if refine.compile_module(directory, "ReaderProof", conclusion) != [refine.axioms("translation")]:
        raise ValueError("unexpected translation proof dependencies")
    print(f"{arch} reader translation checked for all byte streams, at most {bound} reads, "
          f"{len(branches)} branches, {len(parts)} batches", flush=True)


def inventory(directory, expected):
    paths = list(directory.iterdir())
    if (directory.is_symlink() or {p.name for p in paths} != set(expected) or
            any(p.is_symlink() or not p.is_file() for p in paths)):
        raise ValueError("unexpected reader archive inventory")


def binding(inputs, arch, *, signed=False):
    expected = {"escape.exe", "escape.ofuda", "escape.json"}
    if signed:
        expected.add(provenance.MANIFEST)
    inventory(inputs, expected)
    image = (inputs / "escape.exe").read_bytes()
    verdict = approval.parse((inputs / "escape.json").read_bytes())
    ofuda = (inputs / "escape.ofuda").read_bytes()
    pin, build = receipt.bind("escape", 5, arch, image, ofuda, verdict)
    goals = [[row["id"], row["goal"]] for row in approval.parse(ofuda)["obligations"]]
    return image, dict(core=pin, toolchain=build, artifact=verdict["artifact"], ofuda=verdict["ofuda"],
                       goals=goals, reviewed=False)


def regression(inputs, arch, makotoc, *, signed=False):
    """Re-emit the proved Core and require the native verifier's exact release identity."""
    image, entry = binding(inputs, arch, signed=signed)
    package = refine.HERE / "fixtures/escape"
    raw = subprocess.check_output([makotoc.resolve(), "emit-core", package], cwd=package,
                                  env=dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off"),
                                  stdin=subprocess.DEVNULL).removesuffix(b"\n")
    if receipt.digest("core", raw) != entry["core"]:
        raise ValueError("reader Core differs from the verified release")
    return image, raw


def archive(arch, image, raw, entry, origin):
    """Reconstruct every file from checked inputs, independent of the discovery pass."""
    if receipt.digest("core", raw) != entry["core"] or receipt.digest("artifact", image) != entry["artifact"]:
        raise ValueError("reader proof inputs differ from the verified release")
    parts, conclusion = proofs(sorted(REGRESSION_BRANCHES), 2)
    sources = {module + ".lean": refine.module_path(module).read_bytes() for module in MODEL}
    sources.update({name.capitalize() + ".lean": code.encode() for name, code in parts.items()})
    sources["ReaderInput.lean"] = declarations(arch, image, raw, 2).encode()
    sources["ReaderControls.lean"] = CONTROLS.encode()
    sources["ReaderProof.lean"] = conclusion.encode()
    report = dict(architecture=arch, provenance=origin, entry=entry, theorem="translation", bound=2,
                  source_sha256={name: hashlib.sha256(data).hexdigest() for name, data in sources.items()})
    return {**sources, "lean-toolchain": (refine.ROOT / "formal/lean/lean-toolchain").read_bytes(),
            "core.json": raw, "results.json": json.dumps(report, sort_keys=True, separators=(",", ":")).encode()}


def export(directory, destination, files):
    # Publish only sources checked in this invocation. Never ship oleans for consumers to load.
    for name, data in files.items():
        if name.endswith(".lean") or name == "lean-toolchain":
            if (directory / name).read_bytes() != data:
                raise ValueError(f"checked reader proof differs from expected {name}")
    destination.mkdir(parents=True)
    for name, data in files.items():
        (destination / name).write_bytes(data)


def check_archive(directory, inputs, arch, origin, toolchain):
    image, entry = binding(inputs, arch, signed=origin != {"unsigned": True})
    if entry["toolchain"] != toolchain:
        raise ValueError("mixed Windows reader and console toolchains")
    core = directory / "core.json"
    if directory.is_symlink() or core.is_symlink() or not core.is_file():
        raise ValueError("missing or invalid reader Core")
    raw = core.read_bytes()
    files = archive(arch, image, raw, entry, origin)
    inventory(directory, files)
    for name, expected in files.items():
        if (directory / name).read_bytes() != expected:
            raise ValueError(f"incorrect reader proof archive file {name}")
    return raw, entry["goals"], hashlib.sha256(files["results.json"]).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=pe.MACHINES)
    parser.add_argument("--bound", type=int, required=True, help="maximum number of read attempts, including EOF")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--inputs", type=Path, help="local escape regression export")
    parser.add_argument("--makotoc", type=Path, help="fresh compiler for the regression")
    parser.add_argument("--core", type=Path, help="canonical Core of a proof-admitted reader")
    parser.add_argument("--image", type=Path, help="complete PE to compare with --core")
    parser.add_argument("--output", type=Path, help="archive the checked two-read regression in a new directory")
    provenance.add_arguments(parser)
    args = parser.parse_args()
    provenance.check_arguments(parser, args)
    if args.output and (not args.inputs or args.bound != 2 or args.output.exists()):
        parser.error("the regression archive requires --inputs, --bound 2 and a new output directory")
    if args.bound < 0 or args.jobs < 1:
        parser.error("require nonnegative --bound and positive --jobs")
    if args.inputs and args.makotoc and not (args.image or args.core):
        signed = args.run_id is not None
        origin = (provenance.verify(args.inputs, args.arch, args.run_id, args.attempt, args.commit)
                  if signed else {"unsigned": True})
        image, raw = regression(args.inputs, args.arch, args.makotoc, signed=signed)
    elif args.image and args.core and not (args.inputs or args.makotoc):
        image, raw = args.image.read_bytes(), args.core.read_bytes().removesuffix(b"\n")
    else:
        parser.error("supply either --inputs and --makotoc or --image and --core")
    with tempfile.TemporaryDirectory(prefix="windows-reader-") as tmp:
        replay(Path(tmp), args.arch, image, raw, args.bound, args.jobs, controls=bool(args.inputs))
        if args.output:
            _, entry = binding(args.inputs, args.arch, signed=signed)
            export(Path(tmp), args.output, archive(args.arch, image, raw, entry, origin))


if __name__ == "__main__":
    main()
