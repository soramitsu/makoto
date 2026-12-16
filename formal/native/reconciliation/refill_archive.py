#!/usr/bin/env python3
"""Compare the bounded ARM64 generator evidence from a trusted checkout.

The archive supplies data only. Supply --rebuilt, --observed and
--replay to compare a clean proof build and a new, independent link.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import boundary_archive as prior, caller_archive, refill_probe, refill_verify as audit
    from . import room_archive, seed_archive
else:
    import boundary_archive as prior
    import caller_archive
    import refill_probe
    import refill_verify as audit
    import room_archive
    import seed_archive

require, expect = prior.require, prior.expect
RESULTS = "7f88f23a249c7ab45a7f8f575a08e565451eda42b966d75a94a3dfcf5f47c957"


def observation(boundary, machine, path, replay=None):
    raw = path.read_bytes()
    data = refill_probe.check(machine, json.loads(raw))
    require(refill_probe._encode(data) == raw, "noncanonical refill observation")
    if replay is not None:
        require(raw == replay.read_bytes(), "different fresh generator replay")
    # The seeded capture stores an array of receipts. Physical bytes in
    # the reused slot can differ. Compare the logical observations.
    seeded = json.loads((boundary / "projection/seeded/probe.json").read_bytes())
    columns = json.loads((boundary / "observed/observation.json").read_bytes())
    for field in ("rows", "seed", "states_sha256", "final_state", "decisions", "draws", "sums"):
        expect("seeded " + field, data[field], seeded[field])
    for field in ("chunks", "live_bytes", "column_sha256", "sums"):
        expect("bounded " + field, data[field], columns[field])
    require(len(data["visits"]) == 113 and min(data["visits"]) > 0 and
            sum(data["visits"]) == data["instructions"], "missing generator instruction")
    expect("generator coverage", [data["rows"], data["instructions"], len(data["chunks"]),
           data["live_bytes"], len(data["execution_edits"])], [1000000, 42340245, 16, 50000000, 25])
    edits = refill_probe.controls(machine, data)
    expect("observation controls", len(edits), 18)
    return {"rows": data["rows"], "draws": data["draws"], "final_state": data["final_state"],
            "sums": data["sums"], "decisions": data["decisions"], "live_bytes": data["live_bytes"],
            "instructions_per_pattern": data["instructions"], "patterns": data["scratch_patterns"],
            "edge_rows": [case["rows"] for case in data["edge_cases"]],
            "changed_fields": edits, "execution_edits": data["execution_edits"],
            "fresh_match": replay is not None}


def proof(root, rebuilt=None, observed=None, replay=None):
    boundary, out = root / "boundary", root / "proof"
    image = boundary / "observed/project"
    modules, machine = audit.generate(image)
    record = audit.report(boundary, out, modules, machine)
    seed_archive.compare(out / "refill-report.json", record)
    coverage = {k: len(machine[k]) for k in ("setup", "body", "table")}
    coverage.update({k: machine[k] for k in ("rejected_bits", "rejected_data_bits")})
    expect("generator coverage", coverage, {"setup": 29, "body": 84, "table": 12,
           "rejected_bits": 3616, "rejected_data_bits": 768})
    controls = audit.refill_image.controls(image)
    expect("generator reader controls", len(controls), 20)
    result = {"modules": len(modules), "reports": sum(len(m["theorems"]) for m in record["modules"].values()),
              "coverage": coverage, "controls": controls,
              "observation": observation(boundary, machine, root / "replay.json", replay)}
    if observed is not None:
        fresh, other = audit.generate(observed / "project")
        require(fresh == modules and other == machine, "different bounded producer")
        result["fresh_image_match"] = True
    if rebuilt is not None:
        result["identical_rebuild_files"] = caller_archive.compare_proofs(out, rebuilt)
    return result


def check(root, rebuilt=None, observed=None, replay=None):
    count = room_archive.check_inventory(root)
    expect("bounded generator evidence", seed_archive.fingerprint(root), RESULTS)
    old = prior.check(root / "boundary", observed=observed)
    current = proof(root, rebuilt, observed, replay)
    combined = {k: current[k] + old["combined"][k] for k in ("modules", "reports")}
    expect("total coverage", combined, {"modules": 137, "reports": 526})
    return {"files": count, "source": old["source"], "combined": combined, "refill": current,
            "previous_pairs": old["previous_pairs"], "boundary": old["boundary"],
            "study_cases": old["study_cases"], "object_sha256": old["object_sha256"]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--rebuilt", type=Path, help="trusted new build by refill_verify.py")
    p.add_argument("--observed", type=Path, help="fresh output directory of boundary_probe.py")
    p.add_argument("--replay", type=Path, help="fresh report from refill_probe.py")
    args = p.parse_args()
    print(json.dumps(check(args.archive, args.rebuilt, args.observed, args.replay),
                     indent=2, sort_keys=True, allow_nan=False))
