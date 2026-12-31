"""Check large Quantity operations in the interpreter with its default limits."""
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
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with quantity.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha_config", "iroha", "iroha_p2p"), "Expected a linked host trial")
    print(f"Source tree {tree}", flush=True)
    run_comparisons("quantity", args.driver, source / name, tree, b"", {
        "quantity::checked_add": 2,
        "quantity::checked_sub": 3,
        "quantity::checked_mul_count": 3,
        "quantity::at_most": 1,
        "quantity::write_decimal": 2,
        "quantity::parse_decimal": 1,
    })


if __name__ == "__main__":
    main()
