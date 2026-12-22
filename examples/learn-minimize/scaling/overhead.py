"""Build an isolated, paired Rust timing run on recorded costs and shifted quadratics."""
import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path

import benchmark
from paired import build


def prepare(root, previous, reverse_layout=False):
    benchmark.SOLVERS = ("Makoto",)
    benchmark.initialize(build(root, "record", previous))
    with (root / "costs.bin").open("wb") as destination:
        for d in (320, 640):
            for instance in range(11, 16):
                costs = []
                benchmark.run_case(d, 16, instance, budget=256, trace=costs)
                for value in costs:
                    q = round(value * benchmark.SCALE) + 1024 * benchmark.SCALE
                    destination.write(q.to_bytes(16, "little"))
    for version, src in (("previous", previous), ("current", benchmark.SOURCE.parent)):
        if reverse_layout:
            version = "current" if version == "previous" else "previous"
        folder = root / version
        (folder / "minimize").mkdir(parents=True)
        for name in benchmark.sources(src):
            shutil.copyfile(src / name, folder / name)


def run(root, previous, out, short_batches=False, vary_dimensions=False,
        collide_dimensions=False, evict_dimensions=False, reverse_layout=False,
        overflow_dimensions=False, single_unit=False, least=1):
    prepare(root, previous, reverse_layout)
    if out is None:
        shutil.copyfile(benchmark.HERE / "check_inputs.rs", root / "check_inputs.rs")
        subprocess.run(["rustc", "--edition=2021", "-O", "check_inputs.rs"], cwd=root, check=True)
        subprocess.run(["./check_inputs", str(least)], cwd=root, check=True)
        return
    shutil.copyfile(benchmark.HERE / "overhead.rs", root / "overhead.rs")
    flags = ["--cfg", "short_batches"] if short_batches else []
    if single_unit:
        flags.extend(["-C", "codegen-units=1"])
    if vary_dimensions:
        flags.extend(["--cfg", "vary_dimensions"])
    if collide_dimensions:
        flags.extend(["--cfg", "collide_dimensions"])
    if evict_dimensions:
        flags.extend(["--cfg", "evict_dimensions"])
    if overflow_dimensions:
        flags.extend(["--cfg", "overflow_dimensions"])
    subprocess.run(["rustc", "--edition=2021", "-O", *flags, "overhead.rs"], cwd=root, check=True)
    with out.open("x") as dest:
        if reverse_layout:
            # Swap only the header. Each timing stays in its compiled slot,
            # so odd pairs now time the updated optimizer first.
            result = subprocess.run(["./overhead"], cwd=root, capture_output=True,
                                    text=True, check=True)
            head, rows = result.stdout.split("\n", 1)
            if not head.endswith("previous_ns,current_ns"):
                raise ValueError("unexpected native timing columns")
            dest.write(head.replace("previous_ns,current_ns", "current_ns,previous_ns") + "\n")
            dest.write(rows)
        else:
            subprocess.run(["./overhead"], cwd=root, stdout=dest, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", type=Path, required=True)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--out", type=Path, help="Write native timing trials")
    action.add_argument("--check-inputs", action="store_true",
                        help="Compare proposals on recorded streams across span and cache limits")
    parser.add_argument("--movable", type=int, default=1,
                        help="Check only boxes with at least this many movable axes")
    parser.add_argument("--short-batches", action="store_true",
                        help="Alternate after one cycle of sizes instead of ten")
    parser.add_argument("--reverse-layout", action="store_true",
                        help="Swap the two Rust modules and label their times by source version")
    dimensions = parser.add_mutually_exclusive_group()
    dimensions.add_argument("--vary-dimensions", action="store_true",
                            help="Cycle through 320–324 and 640–644 axes")
    dimensions.add_argument("--collide-dimensions", action="store_true",
                            help="Cycle through five sizes six axes apart")
    dimensions.add_argument("--evict-dimensions", action="store_true",
                            help="Cycle through ten sizes six axes apart to exceed six slots")
    dimensions.add_argument("--overflow-dimensions", action="store_true",
                            help="Cycle through twenty sizes six axes apart to exceed twelve slots")
    parser.add_argument("--single-unit", action="store_true",
                        help="Use one Rust code generation unit as a layout control")
    args = parser.parse_args()
    if args.check_inputs and (args.short_batches or args.reverse_layout or args.vary_dimensions
                              or args.collide_dimensions or args.evict_dimensions
                              or args.overflow_dimensions or args.single_unit):
        parser.error("timing options require --out")
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), args.previous, args.out, args.short_batches, args.vary_dimensions,
            args.collide_dimensions, args.evict_dimensions, args.reverse_layout,
            args.overflow_dimensions, args.single_unit, args.movable)
