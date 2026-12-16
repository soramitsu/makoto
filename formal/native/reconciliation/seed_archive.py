#!/usr/bin/env python3
"""Recheck retained receipt-generator evidence without executing archived code.

Run this reader from a trusted checkout. Pass --rebuilt and --observed
to compare a new proof build and interpreter run.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import capture_archive as prior, seed_verify as audit, seed_probe
else:
    import capture_archive as prior
    import seed_verify as audit
    import seed_probe

require, expect, verify = audit.require, audit.expect, audit.verify
fingerprint, compare = prior.fingerprint, prior.compare
RESULTS = "e858867bd8ddf39a1fc93ea52c70aea15ec58503fd9673152fd7e8dbcbdea9fa"


def proof(previous, out):
    modules, machine = audit.generate(previous)
    inherited = set(verify.inventory(previous / "proof"))
    new = {n + "." + ext for n in modules for ext in ("lean", "olean", "log")}
    require(not inherited.intersection(new), "generator shadows a qualified module")
    require(set(verify.inventory(out)) == inherited | new | {"seed-report.json"}, "generator proof inventory")
    record = audit.report(previous, out, modules, machine)
    compare(out / "seed-report.json", record)
    words, lanes = len(machine["words"]), len(machine["table"])
    expect("generator instruction coverage", [words, lanes, machine["rejected_bits"],
           machine["rejected_data_bits"]], [133, 6, 32*words, 64*lanes])
    return {"modules": len(modules), "reports": sum(len(m["theorems"]) for m in record["modules"].values()),
            "words": words, "table_lanes": lanes, "rejected_bits": machine["rejected_bits"],
            "rejected_data_bits": machine["rejected_data_bits"], "image_sha256": machine["image_sha256"],
            "entry": machine["start"], "exit": machine["end"], "seed": machine["seed"]}


def observation(previous, path, driver, earlier, independent=False, fresh=None):
    raw = path.read_bytes()
    data = seed_probe.check(audit.run_path(previous), json.loads(raw), independent)
    require(seed_probe._encode(data) == raw, "noncanonical generator report")
    expect("measured generator", [data["seed"], data["exit"], data["image_sha256"], data["words"]],
           [driver["seed"], driver["exit"], driver["image_sha256"], driver["words"]])
    expect("capture results", [data["rows"], data["sums"]], [earlier["retail_rows"], earlier["retail_totals"]])
    visits, paths = data["visits"], data["decisions"]
    expect("generation counts", [len(visits), sum(visits), visits[90], visits[87], visits[37], visits[97],
           visits[118], visits[117], data["draws"], data["remaining"], data["cursor"]],
           [driver["words"], data["instructions"], data["rows"], data["rows"], paths["payment"],
            paths["maintenance"], paths["waiver"], paths["waiver"], 3*data["rows"]+paths["waiver"],
            0, seed_probe.INPUT + 160*data["rows"] + 122])
    expect("receipt kinds", [paths["maintenance"], paths["payment"]], [data["sums"][0], data["sums"][4]])
    if fresh is not None:
        require(raw == fresh.read_bytes(), "different fresh generator observation")
    return {**{k: v for k, v in data.items() if k != "visits"},
            "fresh_match": fresh is not None, "independent": independent}


def check(root, independent=False, fresh=None, observed=None):
    count = prior.caller.prior.delta_archive.room_archive.check_inventory(root)
    expect("retained generator qualification", fingerprint(root), RESULTS)
    previous = root / "capture"
    base = prior.check(previous, independent)
    current = proof(previous, root / "proof")
    expect("capture image", current["image_sha256"], base["driver"]["image_sha256"])
    combined = {k: base["combined"][k] + current[k] for k in ("modules", "reports")}
    expect("combined proof", combined, {"modules": 114, "reports": 423})
    result = {"files": count, "combined": combined, "source": base["source"], "generator": current,
              "observation": observation(previous, root / "probe.json", current, base["observation"],
                                         independent, observed),
              "previous_pairs": base["previous_pairs"], "previous_correctness": base["previous_correctness"],
              "previous_probe": base["observation"]}
    if fresh is not None:
        result["identical_rebuild_files"] = prior.caller.compare_proofs(root / "proof", fresh)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--independent", action="store_true", help="recompute receipt bytes and earlier streams")
    parser.add_argument("--rebuilt", type=Path, help="new proof directory from seed_verify.py")
    parser.add_argument("--observed", type=Path, help="fresh JSON output of seed_probe.py")
    args = parser.parse_args()
    print(json.dumps(check(args.archive, args.independent, args.rebuilt, args.observed),
                     indent=2, sort_keys=True, allow_nan=False))
