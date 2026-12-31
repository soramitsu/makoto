"""Check packed row selection, canonical table bytes and framed radix bits."""
import argparse
from pathlib import Path

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory


def comparisons(peer):
    expected = {"keyed_lookup::right": 4739, "keyed_lookup::valid_requests": 604}
    if not peer:
        expected["keyed_lookup::valid_requests"] += 3
        expected["state_rows_query::selection"] = 700
        expected["state_rows_query::selection_batch"] = 831
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with selection.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
    print(f"Source tree {tree}", flush=True)
    run_comparisons("selection", args.driver, source / name, tree, b"", comparisons(name == "iroha_p2p"),
                    cases=(5, 16) if name == "iroha" else (3, 8))


if __name__ == "__main__":
    main()
