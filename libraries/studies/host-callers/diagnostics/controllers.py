"""Check the compact account readers and counter suffixes in a linked client or peer export."""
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
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with controllers.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    run_comparisons("controllers", args.driver, source / name, tree, b"", {
        "account_id::ed25519_key": 84, "account_id::ed25519_key_at": 32,
        "account_id::secp256k1_key": 18, "account_id::sm2_key": 28, "ctr32_be::block_at": 144,
    }, cases=(2, 10))


if __name__ == "__main__":
    main()
