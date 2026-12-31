#!/usr/bin/env python3
"""Check that the projection replay refuses one deliberate change at a time.

Operate on trusted, temporary copies. The six altered callers are compiled
and run by driver/test.sh against the same generated C.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import projection as study


def offline(run, original, out):
    baseline, _ = study.replay(run, original, 40)
    shutil.copytree(original, out)
    path = out / "observation.json"
    rejected = []

    def check(label, reason):
        try:
            study.replay(run, out, 40)
        except ValueError as e:
            study.require(reason in str(e), "unexpected failure for " + label + ": " + str(e))
            rejected.append(label)
        else:
            raise ValueError("accepted " + label)

    for key in baseline:
        changed = deepcopy(baseline)
        del changed[key]
        path.write_bytes(study.encode(changed))
        check(key, "changed projection observation")
    path.write_bytes(study.encode(baseline))
    saved = (out / "cpu.csv").read_bytes()
    shutil.copyfile(out / "elapsed.csv", out / "cpu.csv")
    check("repeated clock", "reused clock")
    (out / "cpu.csv").write_bytes(saved)
    timing = out / "timings.json"
    saved = timing.read_bytes()
    timing.write_bytes(saved + b" ")
    check("noncanonical report", "different clock report")
    timing.write_bytes(saved)
    (out / "extra").touch()
    check("extra file", "wrong projection study inventory")
    (out / "extra").unlink()
    path.unlink()
    path.symlink_to((original / path.name).resolve())
    check("indirect observation", "indirect projection result")
    return rejected


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", required=True, type=Path)
    p.add_argument("--study", required=True, type=Path)
    args = p.parse_args()
    with TemporaryDirectory(prefix="projection-controls-") as folder:
        changes = offline(args.run, args.study, Path(folder) / "copy")
        print(json.dumps({"reader_changes": changes}, sort_keys=True, indent=2))
