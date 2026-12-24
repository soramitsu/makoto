"""Reproduce a Makoto 0.1 native-check experiment from public library pins."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]
sys.path.insert(0, str(LIBRARIES))
import checkout


def main():
    pins = checkout.load_export_sources(LIBRARIES)
    trials = checkout.release_patches(HERE, pins)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", choices=sorted(trials))
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    names = checkout.export_release(LIBRARIES, pins, trials, args.package, args.destination)
    print(f"Exported {', '.join(names)} to {args.destination}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"Could not export native-check study. {error}")
