"""Check the full transfer module against its pinned RPC vector and structural mutations."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from check import compile_driver
from libraries.studies.qualification import isolated_env, require
from report import inventory

FIXTURE = "d45b87c6e4951de703764a64ad085e7305691573f37a26efb66f744365b8d844"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="previously built transfer.rs")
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
        driver = args.driver.resolve() if args.driver else compile_driver(work, "transfer")
        subprocess.run([driver, source / name, tree], cwd=work, input=vectors[0], env=isolated_env(work), check=True)


if __name__ == "__main__":
    main()
