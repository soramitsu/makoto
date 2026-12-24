"""Regenerate the combined release archive with the pinned release driver."""
import argparse
from contextlib import contextmanager
from pathlib import Path

import open_loans_release as release

CASES = {"pass": 4, "rotate": 7, "descend": 6}


@contextmanager
def combined_fixtures():
    old = release.CASES, release.example
    try:
        release.CASES = CASES
        release.example = lambda key: f"combined/{key}.mkt"
        yield
    finally:
        release.CASES, release.example = old


def inventory(root):
    with combined_fixtures():
        return release.inventory(root)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("out", "kamotsu", "observer"):
        cli.add_argument("--" + arg, type=Path, required=True)
    args = cli.parse_args()
    with combined_fixtures():
        print(release.produce(args.out, args.kamotsu, args.observer))
