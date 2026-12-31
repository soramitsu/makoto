"""Check selected account membership against independent byte slices."""
import argparse
from pathlib import Path

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with membership.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
    print(f"Source tree {tree}", flush=True)
    run_comparisons("membership", args.driver, source / name, tree, b"",
                    {"certified_outputs::selected": 169}, cases=(5, 6))


if __name__ == "__main__":
    main()
