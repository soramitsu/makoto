#!/usr/bin/env python3
"""Replay the million-row trajectory with Lean 4.30 and leanchecker.

The primary input is an authenticated source-only bundle. Rebuilding it
from the guarded execution requires the pinned base modules, measured
program and captured steps. In both modes check the entire byte string
before elaborating any text. Never import a supplied object file.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import retail_kernel as kernel, trajectory_blocks, trajectory_data, trajectory_join
    from .path_evidence import check, digest, read_regular
else:
    import retail_kernel as kernel
    import trajectory_blocks
    import trajectory_data
    import trajectory_join
    from path_evidence import check, digest, read_regular


# Set only after a full source export, kernel checks and controls.
SOURCES = "53bc0bbda61489ad920295506c85890337d2f6d35ea421e3bba108f8d166c08b"
REPORTS = "4218c87e683ea20a8fd7130aec3d0ee17d4316a9e41d1a90b5193615418344d5"
CHECKPOINTS = "1ea83db269bd3b432f62a959186026169412af54f9fa26992fd7904bc9023ac0"
HANDLER_MODULES = (
    "SailAddition", "SailAddSites", "SailMemoryRead", "SailMemorySites", "SailMemory",
    "SailMemoryAccess", "SailScalar", "SailScalarSites", "SailVectorLane", "SailVector",
    "SailVectorSites", "SailDirect",
)
HANDLER_SOURCES = "3f4129273d6f5b931a43ed3116a10109eb9d770be325fc93d3abe749be0b2d62"
HANDLER_REPORTS = "e9d96995a8c84d60f45129f0398b791a1b37d57e03970ec3f330ae1d6866acb3"
MAX_SOURCE = 192 << 20
LOCAL = Path(__file__).resolve().parent
ROOT = "TrajectoryLoaded"


def closure(files, root=ROOT):
    """The dependency graph is closed over the prior pinned sources and Lean."""
    needed = {}
    todo = [root]
    while todo:
        key = todo.pop()
        if key in needed:
            continue
        check(key in files, "missing trajectory module "+key)
        source = files[key]
        needed[key] = source
        todo.extend(name for name in re.findall(r"^import ([\w.]+)$", source, re.M)
                    if name not in {"Std", "Lean.Elab.Tactic.Basic"})
    return needed


def assemble(base, boot, stream, checkpoint):
    handwritten = {path.stem: read_regular(path, 1 << 20, "bad local source").decode("utf-8")
                   for path in LOCAL.glob("Trajectory*.lean")}
    files = dict(base)
    for group in (handwritten.items(), trajectory_blocks.generate(boot),
                  trajectory_data.generate(boot, stream, checkpoint), trajectory_join.generate(boot)):
        for name, src in group:
            check(name not in files, f"repeated module {name}")
            files[name] = src
    used = closure(files)
    check(files.keys()-base.keys() <= used.keys(), "unused trajectory input")
    return used


def checkpoints(run):
    """Authenticate complete captures, retain only the machine state used by the proof."""
    hasher = sha256()
    states = []
    for i, size in enumerate([542544, 3819294]*15 + [542544, 1391294, 542544]):
        raw = read_regular(run/str(i)/"out", size, "bad checkpoint")
        check(len(raw) == size, "wrong checkpoint length")
        hasher.update(raw)
        states.append(raw[16:4992])
    check(hasher.hexdigest() == CHECKPOINTS, "changed checkpoint data")
    return states


def export(prior, measure, run):
    base = kernel.checked(read_regular(prior, 12 << 20, "bad base sources"))["retail"]
    if __package__:
        from .step_replay import continuous
    else:
        from step_replay import continuous
    data = read_regular(measure, 1 << 20, "bad measured program")
    boot, _ = continuous.boot_image(*continuous.seg.fixtures(data)[:2])
    stream = read_regular(run/"instructions.bin", 1303714456, "bad step capture")

    states = checkpoints(run)
    return kernel.canonical(assemble(base, boot, stream, states.__getitem__))


def checked(raw):
    check(digest(raw) == SOURCES, "unrecognized trajectory sources")
    return json.loads(raw)


def handler_sources():
    """The local extension has its own identity and cannot replace a base module."""
    extra = {name: read_regular(LOCAL/(name+".lean"), 1 << 20, "bad handler module").decode()
             for name in HANDLER_MODULES}
    check(digest(kernel.canonical(extra)) == HANDLER_SOURCES, "changed handler sources")
    return extra


def with_handlers(files):
    extra = handler_sources()
    check(not files.keys() & extra.keys(), "overlapping handler sources")
    joined = files | extra
    check(closure(joined, "SailDirect").keys() == joined.keys(), "unused proof source")
    return joined


def verify(reports, handlers=False):
    if handlers:
        extension = {name: output for name, output in reports.items() if name in HANDLER_MODULES}
        check(digest(kernel.canonical(extension)) == HANDLER_REPORTS, "changed handler proof reports")
        for name in ("faithful", "everyStep", "retail"):
            check(f"'NiuePay.SailDirect.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                  in extension["SailDirect"].splitlines(), "missing handler conclusion or changed axioms")
        reports = {name: output for name, output in reports.items() if name not in HANDLER_MODULES}
    check(digest(kernel.canonical(reports)) == REPORTS, "changed proof dependency reports")
    for module, ns, names in (
        ("RetailTrajectory", "RetailTrajectory", ("agreement", "byteAgreement")),
        (ROOT, "Flat", ("retail", "everyStep")),
    ):
        for name in names:
            conclusion = f"'NiuePay.Trajectory.{ns}.{name}'"
            check(conclusion + " depends on axioms: [propext, Classical.choice, Quot.sound]"
                  in reports[module].splitlines(), "missing conclusion or changed axioms for "+name)


def progress(name, count, total):
    if count % 25 == 0 or count == total:
        print(f"Replayed {count}/{total} modules through {name}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--lean-bin", type=Path)
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 21))
    parser.add_argument("--base", type=Path, help="retail-kernel.json for fresh export")
    parser.add_argument("--measure", type=Path)
    parser.add_argument("--run", type=Path)
    parser.add_argument("--handlers", action="store_true",
                        help="replay direct projected effects and load and store confinement at all 971 sites")
    parser.add_argument("--sources-only", action="store_true", help="authenticate sources without running Lean")
    args = parser.parse_args()
    fresh = (args.base, args.measure, args.run)
    if any(fresh) and not all(fresh):
        parser.error("export requires --base, --measure and --run")
    if not args.sources_only and not args.lean_bin:
        parser.error("--lean-bin is required for proof replay")
    raw = export(*fresh) if all(fresh) else read_regular(args.bundle, MAX_SOURCE, "bad trajectory bundle")
    files = checked(raw)
    if args.handlers:
        files = with_handlers(files)
        print(f"Authenticated {len(HANDLER_MODULES)} additional handler modules. SHA-256 {HANDLER_SOURCES}",
              flush=True)
    if all(fresh):
        with args.bundle.open("xb") as dest:
            dest.write(raw)
    print(f"Authenticated source bundle {SOURCES}. Total modules: {len(files)}", flush=True)
    if args.sources_only:
        print("Skipped proof replay (--sources-only).")
        return
    lean_bin = args.lean_bin.resolve(strict=True)
    version = subprocess.check_output([lean_bin/"lean", "--version"], text=True)
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with TemporaryDirectory(prefix="retail-trajectory-") as tmp:
        reports = kernel.replay(files, Path(tmp)/"proof", lean_bin, args.jobs,
                                stack=262144, progress=progress)
    verify(reports, args.handlers)
    print("Kernel and leanchecker verified all 20,069,979 steps and the checked Core publication.")
    if args.handlers:
        print("Verified projected handlers at all 971 sites and byte confinement for loads and stores.")


if __name__ == "__main__":
    main()
