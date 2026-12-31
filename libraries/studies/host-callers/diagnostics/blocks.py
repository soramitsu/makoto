"""Check the compact chain and peer identifier codecs in a linked client or peer export."""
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
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with blocks.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    run_comparisons("blocks", args.driver, source / name, tree, b"", {
        "chain_id::encode": 261, "chain_id::decode": 771,
        "peer_id::write_ed25519": 8, "peer_id::ed25519_key": 480,
    }, cases=(17, 40))


if __name__ == "__main__":
    main()
