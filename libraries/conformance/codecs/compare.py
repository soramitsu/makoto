"""Compare checked Makoto library consumers with Iroha's locked Rust crate versions."""

import argparse
import subprocess
from pathlib import Path


HERE = Path(__file__).resolve().parent
RECORDS = ("lower hex", "upper hex", "standard base64", "URL base64", "acceptance masks", "Adler-32")


def compare(label: str, command: list, expected: list[bytes]) -> None:
    result = subprocess.run(command, cwd=HERE, check=True, stdout=subprocess.PIPE)
    actual = result.stdout.splitlines()
    if len(actual) != len(RECORDS):
        raise ValueError(f"{label} emitted {len(actual)} records, expected {len(RECORDS)}")
    for record, observed, reference in zip(RECORDS, actual, expected, strict=True):
        if observed != reference:
            raise ValueError(f"{label} disagrees with Rust for {record}")
    print(f"{label} matches Rust on all {len(RECORDS)} records.", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=HERE.parents[2] / "target/debug/kamotsu")
    parser.add_argument("--backend", choices=("both", "interpreter", "native"), default="both")
    args = parser.parse_args()
    kamotsu = args.kamotsu.resolve()
    reference = subprocess.run(["cargo", "run", "--locked", "--offline", "--quiet"],
                               cwd=HERE, check=True, stdout=subprocess.PIPE).stdout.splitlines()
    if len(reference) != len(RECORDS):
        raise ValueError("Rust oracle emitted an unexpected number of records")
    if args.backend in ("both", "interpreter"):
        compare("Interpreter", [kamotsu, "run"], reference)
    if args.backend in ("both", "native"):
        subprocess.run([kamotsu, "build"], cwd=HERE, check=True)
        compare("Checked native executable", [HERE / "target/debug/codec_vectors"], reference)


if __name__ == "__main__":
    main()
