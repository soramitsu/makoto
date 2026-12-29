#!/usr/bin/env python3
"""Relink the fixed bounded caller and independently run the allocation probe.

Use a trusted checkout on the pinned Apple ARM64 host. --run names
delta-run. No program in the archive is loaded for execution. Use
--allocation alone to print the allocation report for a fresh probe.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "crates/makoto-cgen/benchmarks/reconciliation"))
import projection

if __package__:
    from . import boundary_image
else:
    import boundary_image

require = projection.require
PROBE = "6bd477140d015e7f823be9e805a7458cf98d370001720fe29b465a7df7785966"
CHECKER = "reconciliation/boundary_words"


def _allocations(run):
    files = projection.sources(run)
    probe = (HERE / "boundary_alloc.rs").read_bytes()
    require(projection.digest(probe) == PROBE, "different allocation probe")
    # Replace only the entry point in the trusted temporary build.
    files["projection_run.rs"] = probe
    metadata = {
        "probe_sha256": PROBE, "projection_sha256": projection.digest(files["projection.rs"]),
        "object_sha256": projection.oracle.OBJECT, "rustc": projection.oracle.RUSTC,
        "host": projection.oracle.HOST,
    }
    bundle = json.loads(boundary_image.arm.run_checker(CHECKER, ["prepare"], [projection.encode(metadata)]))
    return bundle["report"], files, bundle["stdin"].encode("ascii")


def expected_allocations(run):
    """Regenerate the report offline, including the digest of the probe output."""
    return _allocations(run)[0]


def check_allocations(run):
    report, files, inputs = _allocations(run)
    with TemporaryDirectory(prefix="boundary-alloc-") as tmp:
        program = projection.compile_in(Path(tmp), files)
        actual = subprocess.check_output([program], input=inputs)
    boundary_image.arm.run_checker(CHECKER, ["verify"], [actual])
    return report


def build(run, dest):
    require(not dest.exists(), "use a new observation directory")
    files = projection.sources(run)
    with TemporaryDirectory(prefix="bounded-relink-") as tmp:
        path = Path(tmp)
        program = projection.compile_in(path, files)
        obs = projection.exercise(path, files, program)
        boundary_image.read(program, run)
        allocator = check_allocations(run)
        dest.mkdir()
        # The archive treats the caller solely as bytes.
        (dest / "project").write_bytes(program.read_bytes())
        (dest / "observation.json").write_bytes(projection.encode(obs))
        (dest / "allocation.json").write_bytes(projection.encode(allocator))
    return allocator


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", type=Path, required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--allocation", action="store_true")
    args = p.parse_args()
    if args.allocation:
        sys.stdout.buffer.write(projection.encode(check_allocations(args.run)))
    else:
        report = build(args.run, args.output)
        print("Allocation cases", len(report["cases"]))
        print("Injected failures", report["failures"])
