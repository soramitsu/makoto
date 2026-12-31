"""Check every deployment prefix and refusal at the 64-bit batch limits in a linked client."""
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
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with domain.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha", "Expected a client trial")
    print(f"Source tree {tree}", flush=True)
    # Three domains, 256 prefixes each and a retry for every refused prefix.
    run_comparisons("domain", args.driver, source / name, tree, b"", {
        "payload::read_length": 256,
        "signed_payload::start": 3,
        "signed_payload::push": 3 * 256 + 3 * 128 - 2,
        "asset_amount_isi::next": 27,
        "asset_amount_isi::batch_gas": 27,
    })


if __name__ == "__main__":
    main()
