#!/usr/bin/env python3
"""Check the count-first Linux archive and exercise offline comparisons.

With --previous, also reconstruct the earlier report from its two guest
builds and logs. All test changes stay in memory or in a temporary file.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import tempfile

import room_linux as audit


def check(archive, previous=None):
    current = audit.check(archive, count=True)
    grouped = json.loads((archive / "checks/grouped-linux.json").read_bytes())
    if previous is not None:
        audit.require(grouped == audit.check(previous, grouped=True),
                      "earlier report differs from both grouped guest runs")
    rejected = []

    def reject(label, reason, fn, *args, **kwargs):
        try:
            fn(*args, **kwargs)
        except SystemExit as error:
            audit.require(reason in str(error), f"{label} raised {error}")
            rejected.append(label)
        else:
            raise ValueError("accepted " + label)

    reject("ambiguous variant", "select only one", audit.release, archive, grouped=True, count=True)
    changed = deepcopy(current)
    changed["results"][-2] = "total 6664493 checks, 0 mismatches"
    reject("missing oracle errors", "results differ", audit.comparison, grouped, changed)
    with tempfile.TemporaryDirectory(prefix="linux-comparison-") as work:
        console = Path(work) / "console.log"
        for directory, (target, _) in audit.COUNT_BUILDS.items():
            text = (archive / "linux" / directory / "console.log").read_text()
            cases = (
                ("changed oracle row", "MISMATCH row", "MISMATCH other", "test transcript"),
                ("changed receipt sum", "10690050)", "10690051)", "guest results"),
                ("missing control", "control-1", "control-0", "guest results"),
            )
            for label, old, new, reason in cases:
                trial = text.replace(old, new, 1)
                audit.require(text != trial, "missing test input " + old)
                console.write_text(trial)
                # Change both copies so the comparison must inspect their contents.
                reject(target + " " + label, reason, audit.results, console, target, trial + "\n")
            for group, key, why in (("inputs", "selfcheck.rs", "Linux fixture"),
                                    ("exports", "record_batch", "function set"),
                                    ("exports", "record_one", "function set")):
                changed = deepcopy(current)
                changed[target][group][key] = (grouped[target][group][key]
                                              if key == "record_batch" else None)
                reject(target + " " + key, why, audit.comparison, grouped, changed)
    return {"rejected": rejected, "compared_lines": current["same_lines"],
            "regenerated_grouped": previous is not None}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--previous", type=Path, help="original grouped archive with linux/")
    args = parser.parse_args()
    print(json.dumps(check(args.archive, args.previous), indent=2, sort_keys=True))
