"""Compare every byte pair, bounded appends and wire signatures on linked exports."""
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
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with bytes.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    run_comparisons("bytes", args.driver, source / name, tree, b"", {
        "subtle::reveal": 2, "subtle::from_byte": 256, "subtle::byte_equal": 256**2,
        "subtle::select_byte": 2 * 256**2, "subtle::equal": 225, "subtle::equal_range": 343,
        "arrayvec::new": 6, "arrayvec::len": 20, "arrayvec::try_push": 120,
        "arrayvec::pop": 120, "arrayvec::truncate": 140, "arrayvec::try_extend_from_slice": 5880,
        "ed25519::from_components": 256, "ed25519::from_bytes": 256,
        "ed25519::from_slice": 384, "ed25519::to_bytes": 256,
    }, cases=(6, 32))


if __name__ == "__main__":
    main()
