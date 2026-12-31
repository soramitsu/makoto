"""Check complete keyed directory outputs against the Iroha Rust resolver."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

from check import check_record_comparisons, compile_driver, run_driver
from libraries.studies.qualification import require
from report import inventory


# Bind the caller extents and expected decisions to the original byte strings.
CASES = "0076e9c4412e7cd03833e9bdd474eeb2a73c4ce46df8503abc469867eea07341"
VECTORS = "f12b747ec4fe20d5b72e5f3c658e301e9b3b12450e9d7feccd83fd7f54c3e70e"


def checked_inputs(vectors):
    cases = (vectors / "cases.txt").read_bytes()
    require(hashlib.sha256(cases).hexdigest() == CASES, "Review the directory case inventory")
    files = set()
    for line in cases.decode().splitlines():
        _, wire, _, key, _, _, expected = line.split()
        files.update([wire, key, expected])
    digest = hashlib.sha256()
    for name in sorted(files - {"-"}):
        digest.update(name.encode() + b"\0" + hashlib.sha256((vectors / name).read_bytes()).digest())
    require(digest.hexdigest() == VECTORS, "Review the Rust directory vectors")
    # The driver reads no files. Put the pinned contents in place of their names.
    rows = []
    for line in cases.decode().splitlines():
        label, wire, used, key, scratch, capacity, expected = line.split()
        wire, key, expected = ["-" if name == "-" else (vectors / name).read_bytes().hex() or "-"
                               for name in (wire, key, expected)]
        rows.append(f"{label} {wire} {used} {key} {scratch} {capacity} {expected}\n")
    return "".join(rows).encode()


def generate(source, deps, work):
    conformance = source / "iroha_data_model/conformance"
    sys.path.insert(0, str(conformance / "keyed_lookup"))
    from compare import artifacts, crc64

    model, codec = artifacts(deps)
    reference = work / "reference"
    subprocess.run(["rustc", "--edition=2024", conformance / "keyed_schema/reference.rs",
                    "--extern", f"iroha_data_model={model}", "--extern", f"norito={codec}",
                    "-L", f"dependency={deps}", "-o", reference], check=True)
    subprocess.run([reference, work], check=True)
    # The stock generator asserts the decision and output for its own inputs.
    # Also check mutations with fresh checksums against that same resolver.
    wire = (work / "valid-0").read_bytes()
    pin = work / "example-pin"
    lines = []

    def case(label, data, expected="-", *, key="example-pin", scratch=84, cap=175, used=None):
        size = (work / data).stat().st_size if used is None else used
        lines.append(f"{label} {data} {size} {key} {scratch} {cap} {expected}\n")

    valid = sorted(p.name for p in work.glob("valid-*"))
    invalid = sorted(p.name for p in work.glob("invalid-*"))
    require(len(valid) == 6 and len(invalid) == 10, "Review deployment vectors")
    for name in valid:
        case(name, name, "example-directory")
    for name in invalid:
        case(name, name)
    case("empty", "empty-bundle", "empty-directory", key="empty-pin", scratch=0, cap=43)
    length = (work / "example-directory").stat().st_size
    case("exact", "valid-0", "example-directory", cap=length)
    case("short-output", "valid-0", cap=length - 1)
    case("short-work", "valid-0", scratch=83)
    case("bad-pin", "valid-0", key="empty-pin")
    for size in (0, 39, 40, 41, 255, len(wire) - 1, len(wire) + 1, 16_777_217):
        case(f"extent-{size}", "valid-0", used=size)
    for i in [*range(40), *range(40, len(wire), 37), len(wire) - 1]:
        changed = bytearray(wire)
        changed[i] ^= 1
        if i >= 40:
            changed[31:39] = crc64(changed[40:])
        name = f"flip-{i}"
        path = work / name
        path.write_bytes(changed)
        result = subprocess.run([reference, path, pin], capture_output=True, timeout=30)
        require(result.returncode in (0, 1), f"Rust resolver error at byte {i}: {result.stderr!r}")
        if result.returncode == 0:
            require(result.stdout == (work / "example-directory").read_bytes(), "Unexpected directory")
            case(name, name, "example-directory")
        else:
            require(not result.stdout, "Rust resolver returned bytes on refusal")
            case(name, name)
    (work / "cases.txt").write_text("".join(lines))
    reference.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="complete iroha or iroha_p2p trial export")
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--deps", type=Path, help="Iroha target/debug/deps built with the active rustc")
    inputs.add_argument("--vectors", type=Path, help="previously generated Rust cases for offline replay")
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with schema.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="makoto-keyed-") as tmp:
        work = Path(tmp).resolve()
        driver = args.driver.resolve() if args.driver else compile_driver(work, "schema", source / name, tree)
        vectors = args.vectors.resolve() if args.vectors else work
        if args.deps:
            generate(source, args.deps.resolve(), work)
        output = run_driver(driver, "schema", tree, checked_inputs(vectors), work)
        check_record_comparisons(output, "97 directory cases passed (15 accepted, 97 with contracts)")
        print(output, end="")


if __name__ == "__main__":
    main()
