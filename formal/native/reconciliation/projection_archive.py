#!/usr/bin/env python3
"""Validate the fixed bounded-caller qualification from a trusted checkout.

All files under --archive are data. Use --rebuilt and --observed to
compare the new proof files and an independently compiled local probe.
"""
import argparse
import json
from pathlib import Path
import sys

if __package__:
    from . import seed_archive as prior, projection_verify as audit
else:
    import seed_archive as prior
    import projection_verify as audit

BENCH = Path(__file__).resolve().parents[3] / "crates/makoto-cgen/benchmarks/reconciliation"
sys.path.insert(0, str(BENCH))
import projection

require, expect = prior.require, prior.expect
RESULTS = "4e2a656251e334f65ddfb432f22ad6d1e0542ac30bb389ef732263361d20a125"


def proof(seeded, out):
    record = audit.report(seeded, out)
    prior.compare(out / "projection-report.json", record)
    return {"modules": len(record["modules"]),
            "reports": sum(len(m["theorems"]) for m in record["modules"].values())}


def study(root, source, observed):
    seeded = root / "seeded"
    run = audit.previous.run_path(seeded / "capture")
    report, clocks = projection.replay(run, root / "study", 40, independent=True)
    expect("generator sums", report["sums"], source["sums"])
    expect("workload seed", source["seed"], projection.oracle.SEED)
    expect("receipt count", source["rows"], projection.oracle.ROWS)
    if observed is not None:
        require(observed.read_bytes() == (root / "study/observation.json").read_bytes(),
                "different fresh projection observation")
    return {"cases": sum(report["checks"]["outcomes_by_code"]), "checks": report["checks"],
            "old_payload_capacity": report["old_payload_capacity"],
            "new_payload_capacity": report["new_payload_capacity"],
            "live_bytes": report["live_bytes"], "batches": len(report["chunks"]),
            "last_batch": report["chunks"][-1][1] - report["chunks"][-1][0],
            "object_sha256": report["object_sha256"], "sums": report["sums"],
            "fresh_match": observed is not None, "timings": clocks}


def check(root, rebuilt=None, observed=None):
    count = prior.prior.caller.prior.delta_archive.room_archive.check_inventory(root)
    expect("bounded projection evidence", prior.fingerprint(root), RESULTS)
    seeded = root / "seeded"
    old = prior.check(seeded)
    current = proof(seeded, root / "proof")
    combined = {k: current[k] + old["combined"][k] for k in ("modules", "reports")}
    expect("total proof coverage", combined, {"modules": 122, "reports": 462})
    result = {"files": count, "source": old["source"], "projection": current,
              "combined": combined, "previous_pairs": old["previous_pairs"],
              "study": study(root, old["observation"], observed),
              "load": json.loads((root / "load.json").read_bytes())}
    if rebuilt is not None:
        result["identical_rebuild_files"] = prior.prior.caller.compare_proofs(root / "proof", rebuilt)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--rebuilt", type=Path, help="new proof output of projection_verify.py")
    p.add_argument("--observed", type=Path, help="new JSON report from projection.py --observe")
    args = p.parse_args()
    print(json.dumps(check(args.archive, args.rebuilt, args.observed), indent=2, sort_keys=True,
                     allow_nan=False))
