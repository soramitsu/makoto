"""Qualify POLYVAL and GHASH in disposable standalone exports of the trial patches."""
import argparse
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]
sys.path.insert(0, str(LIBRARIES.parent))
from libraries import checkout
from libraries.studies.qualification import (isolated_env, private_compiler, qualify_export,
                                             reject_zero_weights, require)

# The GHASH closure includes all twelve POLYVAL examples.
CASES = {"polyval": (183, 12), "ghash": (253, 22)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=LIBRARIES.parent / "target/makoto/bin/kamotsu")
    parser.add_argument("--native", action="store_true", help="compare checked native execution")
    parser.add_argument("--sanitize", action="store_true", help="include native, ASan and TSan on Apple ARM64")
    args = parser.parse_args()
    pins = checkout.load_export_sources(LIBRARIES)
    overlays = checkout.release_patches(HERE, pins)
    with tempfile.TemporaryDirectory(prefix="makoto-fields-") as tmp:
        work = Path(tmp).resolve()
        tool = private_compiler(args.kamotsu, work)
        for name, (goals, cases) in CASES.items():
            export = work / name
            names = checkout.export_release(LIBRARIES, pins, overlays, name, export)
            require(set(names) == {"polyval", name}, f"Unexpected dependencies of {name}")
            env = isolated_env(work)
            qualify_export(tool, export / name, env, goals=goals, cases=cases,
                           profile="makoto-linear/3", capabilities=[],
                           native=args.native or args.sanitize, sanitize=args.sanitize)
            reject_zero_weights(tool, export / name, env, f"{name}::update_padded_range#s26.bounds.1")


if __name__ == "__main__":
    main()
