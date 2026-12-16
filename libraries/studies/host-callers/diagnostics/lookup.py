"""Compare keyed_lookup::open and open_batch in the linked trial with Rust witnesses.

Run with EXPORT --deps /path/to/iroha/target/debug/deps using the Rust toolchain
that built Iroha. Supply --driver FILE to reuse a compiled lookup.rs, or
--vectors DIR instead of --deps to replay a retained cases.bin offline.
"""

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

from check import check_record_comparisons, compile_driver
from libraries.studies.qualification import isolated_env, require
from report import inventory

# Bind the expected presence bits, original values, pins and all rejection cases
# as well as the encoded proofs. Offline replay uses exactly the same input.
CASES_SHA256 = "193898d371db8ca59a50bafc76614d46208ceace0baec2fd4c0d84855e117491"


def generate(source, deps, work):
    sys.path.insert(0, str(source / "iroha_data_model/conformance/keyed_lookup"))
    from compare import batch_cases, build_reference, cases

    reference = work / "reference"
    build_reference(deps, reference)
    subprocess.run([reference, work], check=True)
    singles = [sample.encode() for sample in cases(work)]
    batches = list(batch_cases(work))
    require(len(singles) == 1172 and len(batches) == 60, "Review the lookup case inventory")
    (work / "cases.bin").write_bytes(b"".join(singles + batches) + b"\x00")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="complete iroha or iroha_p2p trial export")
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--deps", type=Path, help="Iroha target/debug/deps built with the active rustc")
    inputs.add_argument("--vectors", type=Path, help="directory with previously generated cases.bin")
    parser.add_argument("--driver", type=Path, help="previously built lookup.rs")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="makoto-lookup-") as tmp:
        work = Path(tmp).resolve()
        vectors = args.vectors.resolve() if args.vectors else work
        if args.deps:
            generate(source, args.deps.resolve(), work)
        data = (vectors / "cases.bin").read_bytes()
        require(hashlib.sha256(data).hexdigest() == CASES_SHA256, "Review the keyed lookup vectors")
        driver = args.driver.resolve() if args.driver else compile_driver(work, "lookup")
        output = subprocess.check_output([driver, source / name, tree], cwd=work, input=data,
                                         env=isolated_env(work)).decode()
        check_record_comparisons(output, "1172 single and 60 batch replies matched (6 accepted, 1232 with contracts, ")
        print(output, end="")


if __name__ == "__main__":
    main()
