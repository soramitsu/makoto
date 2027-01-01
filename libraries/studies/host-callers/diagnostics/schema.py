"""Check complete keyed directory outputs against the recorded Iroha Rust resolver."""
import argparse
import gzip
import hashlib
from pathlib import Path
import tempfile

from check import check_record_comparisons, compile_driver, run_driver
from libraries.studies.qualification import require
from report import inventory


# schema_vectors.gz holds each file as NAME HEX. These pins date from the runs
# against the Rust resolver. They bind the caller extents and the expected
# decisions to the original byte strings.
RECORDED = Path(__file__).with_name("schema_vectors.gz")
CASES = "0076e9c4412e7cd03833e9bdd474eeb2a73c4ce46df8503abc469867eea07341"
VECTORS = "f12b747ec4fe20d5b72e5f3c658e301e9b3b12450e9d7feccd83fd7f54c3e70e"


def checked_inputs():
    lines = gzip.decompress(RECORDED.read_bytes()).decode().splitlines()
    vectors = {name: bytes.fromhex(data) for name, data in (line.split(" ") for line in lines)}
    cases = vectors["cases.txt"]
    require(hashlib.sha256(cases).hexdigest() == CASES, "Review the directory case inventory")
    files = set()
    for line in cases.decode().splitlines():
        _, wire, _, key, _, _, expected = line.split()
        files.update([wire, key, expected])
    digest = hashlib.sha256()
    for name in sorted(files - {"-"}):
        digest.update(name.encode() + b"\0" + hashlib.sha256(vectors[name]).digest())
    require(files - {"-"} == vectors.keys() - {"cases.txt"} and digest.hexdigest() == VECTORS,
            "Review the Rust directory vectors")
    # The driver reads no files. Put the pinned contents in place of their names.
    rows = []
    for line in cases.decode().splitlines():
        label, wire, used, key, scratch, capacity, expected = line.split()
        wire, key, expected = ["-" if name == "-" else vectors[name].hex() or "-"
                               for name in (wire, key, expected)]
        rows.append(f"{label} {wire} {used} {key} {scratch} {capacity} {expected}\n")
    return "".join(rows).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="complete iroha or iroha_p2p trial export")
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with schema.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="makoto-keyed-") as tmp:
        work = Path(tmp).resolve()
        driver = args.driver.resolve() if args.driver else compile_driver(work, "schema", source / name, tree)
        output = run_driver(driver, "schema", tree, checked_inputs(), work)
        check_record_comparisons(output, "97 directory cases passed (15 accepted, 97 with contracts)")
        print(output, end="")


if __name__ == "__main__":
    main()
