"""Check the client's Torii tests, subscription frame bytes and decimal height paths."""
import argparse
from pathlib import Path

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory


EXPECTED = {
    "torii_http::block_subscription": 363,
    "torii_http::height_path": 318,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with subscription.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha", "Expected the client trial")
    print(f"Source tree {tree}", flush=True)
    run_comparisons("subscription", args.driver, source / name, tree, b"", EXPECTED, cases=(6, 30))


if __name__ == "__main__":
    main()
