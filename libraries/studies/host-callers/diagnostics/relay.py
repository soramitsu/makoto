"""Exercise the entire SoraNet relay ciphertext slice and the nonzero policy."""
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
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with relay.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha_p2p", "Expected a linked peer trial")
    print(f"Source tree {tree}", flush=True)
    run_comparisons("relay", args.driver, source / name, tree, b"", {"soranet_session::relay_ciphertext": 1107})


if __name__ == "__main__":
    main()
