"""Check all local client cases and RFC 8032 key derivation, signing and verification."""
import argparse
from pathlib import Path
import tempfile

if __package__:
    from .check import compile_driver, run_driver
else:
    from check import compile_driver, run_driver
from libraries.studies.qualification import require
from report import inventory


def validate(kind, output):
    lines = output.splitlines()
    if kind == "queries":
        require(lines == ["12 tests, 60 examples"], f"Expected all linked query tests and examples, got {lines}")
    else:
        methods = ["public_key", "sign", "verify_strict", "verify_prime_order_range"]
        expected = ["5 tests, 12 examples", *(f"ed25519_dalek::{method} matched 1 calls" for method in methods)]
        require(lines == expected, f"Expected all four RFC 8032 checks, got {lines}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--queries", type=Path, help="program built by driver.sh with queries.mkt")
    parser.add_argument("--ed-rfc", type=Path, help="program built by driver.sh with ed_rfc.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="interface-cases-") as tmp:
        work = Path(tmp).resolve()
        cases = [("ed_rfc", args.ed_rfc)]
        if name == "iroha":
            cases.append(("queries", args.queries))
        for kind, prebuilt in cases:
            driver = prebuilt.resolve() if prebuilt else compile_driver(work, kind, source / name, tree)
            output = run_driver(driver, kind, tree, b"", work)
            validate(kind, output)
            print(output, end="")


if __name__ == "__main__":
    main()
