#!/usr/bin/env python3
"""Relink the fixed bounded caller and independently run the allocation probe.

Use a trusted checkout on the pinned Apple ARM64 host. --run names
delta-run. No program in the archive is loaded for execution.
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import boundary_alloc, boundary_image
else:
    import boundary_alloc
    import boundary_image

projection = boundary_alloc.projection
require = projection.require


def build(run, dest):
    require(not dest.exists(), "use a new observation directory")
    files = projection.sources(run)
    with TemporaryDirectory(prefix="bounded-relink-") as tmp:
        path = Path(tmp)
        program = projection.compile_in(path, files)
        obs = projection.exercise(path, files, program)
        boundary_image.read(program, run)
        allocator = boundary_alloc.check(run)
        dest.mkdir()
        # The archive treats the caller solely as bytes.
        (dest / "project").write_bytes(program.read_bytes())
        (dest / "observation.json").write_bytes(projection.encode(obs))
        (dest / "allocation.json").write_bytes(projection.encode(allocator))
    return allocator


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    report = build(args.run, args.output)
    print("Allocation cases", len(report["cases"]))
    print("Injected failures", report["failures"])
