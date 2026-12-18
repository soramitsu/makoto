"""Check all local client cases and RFC 8032 key derivation, signing and verification."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

if __package__:
    from .check import compile_driver
else:
    from check import compile_driver
from libraries.studies.qualification import isolated_env, require
from report import inventory


def validate(kind, output):
    lines = output.splitlines()
    if kind == "queries":
        require(len(lines) == 1 and re.fullmatch(r"12 tests, 60 examples and [1-9]\d* checks held", lines[0]),
                f"Expected all linked query tests and examples, got {lines}")
    else:
        methods = ["public_key", "sign", "verify_strict", "verify_prime_order_range"]
        require(len(lines) == len(methods), "Expected all four RFC 8032 checks")
        for line, method in zip(lines, methods, strict=True):
            require(re.fullmatch(rf"ed25519_dalek::{method} matched, "
                                 r"[1-9]\d* steps, [1-9]\d* held, 0 unknown", line),
                    f"Expected successful {method}, got {line}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--queries", type=Path, help="previously built queries.rs")
    parser.add_argument("--ed-rfc", type=Path, help="previously built ed_rfc.rs")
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
            driver = prebuilt.resolve() if prebuilt else compile_driver(work, kind)
            output = subprocess.check_output([driver, source / name, tree], cwd=work, input=b"",
                                             env=isolated_env(work)).decode()
            validate(kind, output)
            print(output, end="")


if __name__ == "__main__":
    main()
