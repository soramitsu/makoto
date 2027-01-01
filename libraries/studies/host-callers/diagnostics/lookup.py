"""Compare keyed_lookup::open and open_batch in the linked trial with Rust witnesses.

The witnesses are recorded in lookup_vectors.gz. Supply --driver FILE to reuse
a driver.sh build.
"""

import argparse
import gzip
import hashlib
from pathlib import Path
import tempfile

from check import check_record_comparisons, compile_driver, run_driver
from libraries.studies.qualification import require
from report import inventory

# Bind the expected presence bits, original values, pins and all rejection cases
# as well as the encoded proofs. The pin dates from the runs that generated the
# witnesses with Iroha's Rust data model.
RECORDED = Path(__file__).with_name("lookup_vectors.gz")
CASES_SHA256 = "193898d371db8ca59a50bafc76614d46208ceace0baec2fd4c0d84855e117491"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="complete iroha or iroha_p2p trial export")
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with lookup.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="makoto-lookup-") as tmp:
        work = Path(tmp).resolve()
        data = gzip.decompress(RECORDED.read_bytes())
        require(hashlib.sha256(data).hexdigest() == CASES_SHA256, "Review the keyed lookup vectors")
        driver = args.driver.resolve() if args.driver else compile_driver(work, "lookup", source / name, tree)
        output = run_driver(driver, "lookup", tree, data, work)
        check_record_comparisons(output, "1172 single and 60 batch replies matched (6 accepted, 1232 with contracts)")
        print(output, end="")


if __name__ == "__main__":
    main()
