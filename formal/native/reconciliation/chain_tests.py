#!/usr/bin/env python3
"""Change the chained comparison and update its outer digests. No native execution."""
import argparse
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

if __package__:
    from . import input_tests, room_tests, verify
else:
    import input_tests
    import room_tests
    import verify

import room_chain


def check(primary, chain):
    room_chain.check(primary, chain)
    rejected = []
    with TemporaryDirectory(prefix="chain-tests-") as temp:
        root = shutil.copytree(chain, Path(temp) / "chain", symlinks=True)
        verify.inventory(root)

        def reject(label, reason):
            try:
                room_chain.check(primary, root)
            except ValueError as error:
                verify.require(reason in str(error), "wrong error for " + label + ": " + str(error))
                rejected.append(label)
            else:
                raise ValueError("accepted " + label)

        for name, replacement, reason in [
            ("selfcheck.rs", (primary / "selfcheck.rs").read_bytes(), "changed build inputs"),
            ("main.rs", (root / "main.rs").read_bytes() + b" ", "changed build inputs"),
            ("kernel.o", (root / "kernel.o").read_bytes() + b" ", "different C object"),
        ]:
            with input_tests.reindexed(root, root / name, replacement):
                reject(name, reason)

        first, repeat = root / "first", root / "repeat"
        meta = json.loads((repeat / "manifest.json").read_bytes())
        meta["exit"] = 2 if meta["exit"] == 0 else 0
        with input_tests.reindexed(root, repeat / "manifest.json", json.dumps(meta).encode()):
            reject("reversed gate", "exit disagrees")
        with (room_tests.edited(repeat / "trials.csv", (first / "trials.csv").read_bytes()),
              room_tests.edited(repeat / "measurement.log", (first / "measurement.log").read_bytes()),
              input_tests.reindexed(root, repeat / "manifest.json", (first / "manifest.json").read_bytes())):
            reject("duplicated run", "duplicate trial data")
    return {"count": len(rejected), "rejected": rejected}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("primary", type=Path)
    p.add_argument("chain", type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.primary, args.chain), sort_keys=True))
