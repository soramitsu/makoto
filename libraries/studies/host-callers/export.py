"""Export an unfinished host migration for proof work in a new directory."""
import argparse
from pathlib import Path
import sys
import tomllib

if __package__:
    from .report import inventory
else:
    from report import inventory

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]
sys.path.insert(0, str(LIBRARIES))
import checkout


def main():
    pins = checkout.load_sources(LIBRARIES)
    trial = checkout.release_patches(HERE, pins, services=True)
    parser = argparse.ArgumentParser(description=__doc__)
    roots = tomllib.loads((HERE / "sources.toml").read_text())["services"]
    parser.add_argument("package", choices=sorted(roots))
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    released = checkout.release_patches(LIBRARIES, pins, services=True)
    if trial.keys() & released.keys():
        raise ValueError("A trial patch would replace a catalog export. Check the current pins.")
    names = checkout.export_release(LIBRARIES, pins, released | trial, args.package,
                                    args.destination, services=True)
    name, _, tree = inventory(args.destination)
    if name != args.package:
        raise ValueError(f"Expected {args.package} as the root of the export, found {name}")
    print(f"Exported {len(names)} packages for the {name} study.")
    print(f"Source tree {tree}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"Could not export host migration. {error}")
