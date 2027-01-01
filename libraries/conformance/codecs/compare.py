"""Run the Makoto codec consumer against the independent Makoto reference."""

import argparse
import hashlib
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECORDS = ("lower hex", "upper hex", "standard base64", "URL base64", "acceptance masks", "Adler-32")
# Original codec-reference output, including spaces and line endings.
REFERENCE = "ad94b7fd4de5051d5ca64df96320d31c2856a004708ede9cb19d9235e87ed8a6"


def build(generated: bytes, output: Path, *, tests=False) -> None:
    flags = ["-DMAKOTO_TEST"] if tests else []
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-Werror=return-type",
                    *flags, "-x", "c", "-", "-o", output], input=generated, check=True)


def compare(label: str, command: list, expected: list[bytes]) -> None:
    result = subprocess.run(command, cwd=HERE, check=True, stdout=subprocess.PIPE)
    actual = result.stdout.splitlines()
    if len(actual) != len(RECORDS):
        raise ValueError(f"{label} emitted {len(actual)} records, expected {len(RECORDS)}")
    for record, observed, reference in zip(RECORDS, actual, expected):
        if observed != reference:
            raise ValueError(f"{label} disagrees with the reference for {record}")
    print(f"{label} matches all {len(RECORDS)} reference records.", flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=ROOT / "target/toolchain/makoto-seed")
    parser.add_argument("--kamotsu", type=Path, help="also compare an existing Kamotsu executable")
    parser.add_argument("--backend", choices=("both", "interpreter", "native"),
                        help="select a legacy Kamotsu comparison")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-codecs-") as directory:
        work = Path(directory)
        oracle = ROOT / "toolchain/maintainer/codecs.mkt"
        build(subprocess.check_output([args.seed], input=oracle.read_bytes()), work / "reference")
        lines = subprocess.check_output([work / "reference"])
        if hashlib.sha256(lines).hexdigest() != REFERENCE or len(lines.splitlines()) != len(RECORDS):
            raise ValueError("The independent Makoto oracle differs from the pinned six records")
        reference = lines.splitlines()

        modules = ("hex", "base64", "adler2")
        shutil.copyfile(HERE / "src/main.mkt", work / "main.mkt")
        for name in modules:
            for suffix in (".mkt", ".spec.mkt", ".proof.mkt"):
                source = HERE.parents[1] / name / "src" / (name + suffix)
                if suffix == ".proof.mkt" and not source.exists():
                    continue
                shutil.copyfile(source, work / source.name)
        source = subprocess.check_output(["sh", ROOT / "toolchain/input.sh", work, *modules])
        if source.splitlines().count(b"#[test]") < 8:
            raise ValueError("Missing codec tests in the linked input")
        generated = subprocess.check_output([args.seed], input=source)
        build(generated, work / "tests", tests=True)
        subprocess.run([work / "tests"], check=True)
        build(generated, work / "consumer")
        compare("Self-hosted Makoto", [work / "consumer"], reference)

    if args.kamotsu is None and args.backend is None:
        return
    kamotsu = (args.kamotsu or ROOT / "target/makoto/bin/kamotsu").resolve()
    backend = args.backend or "both"
    if backend in ("both", "interpreter"):
        compare("Interpreter", [kamotsu, "run"], reference)
    if backend in ("both", "native"):
        subprocess.run([kamotsu, "build"], cwd=HERE, check=True)
        compare("Checked native executable", [HERE / "target/debug/codec_vectors"], reference)


if __name__ == "__main__":
    main()
