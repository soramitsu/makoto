"""Check the full transfer module against its pinned RPC vector and structural mutations."""
import argparse
import hashlib
from pathlib import Path
import re
import tempfile

if __package__:
    from .check import compile_driver, run_driver
else:
    from check import compile_driver, run_driver
from libraries.studies.qualification import require
from report import inventory

FIXTURE = "d45b87c6e4951de703764a64ad085e7305691573f37a26efb66f744365b8d844"


def check_transcript(output):
    """Reject an older or partial driver even when its process exits successfully."""
    expected = [
        "8 tests, 24 examples",
        "1160 instruction and cursor cases matched, including all truncations and one low-bit edit per byte",
        "217 compact amounts matched, including unrepresentable scales and redundant sign bytes",
        "660 quantity width and framing cases matched",
        "396 compact fields and 2772 enum tags matched, including cursor state, truncations and trailers",
        "794 route, context and fee acceptance decisions matched",
        "All 65,536 UUID version and variant pairs matched (1024 accepted)",
    ]
    if output.splitlines() != expected:
        raise ValueError(f"Unexpected transfer comparison results\n{output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with transfer.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    code = (source / "iroha_data_model/src/transfer_input.mkt").read_text()
    vectors = [bytes.fromhex(value) for value in re.findall(r'let bytes_hex = b"([a-f0-9]{570})";', code)]
    require(len(vectors) == 1 and hashlib.sha256(vectors[0]).hexdigest() == FIXTURE,
            "Review the upstream transfer RPC fixture")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="transfer-input-") as tmp:
        work = Path(tmp).resolve()
        driver = args.driver.resolve() if args.driver else compile_driver(work, "transfer", source / name, tree)
        output = run_driver(driver, "transfer", tree, vectors[0], work)
        check_transcript(output)
        print(output, end="")


if __name__ == "__main__":
    main()
