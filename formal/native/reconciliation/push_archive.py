#!/usr/bin/env python3
"""Validate bounded push evidence as data from a trusted checkout.

--rebuilt compares all proof files. --observed supplies the fresh
boundary_probe.py directory. --generator and --replay supply the
new refill_probe.py and push_probe.py JSON files, respectively.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import caller_archive, push_probe, push_verify as audit, refill_archive as prior
    from . import room_archive, seed_archive
else:
    import caller_archive
    import push_probe
    import push_verify as audit
    import refill_archive as prior
    import room_archive
    import seed_archive

require, expect = prior.require, prior.expect
RESULTS = "2247db6ac7c6439ded8969e0ad86830715be2696d0e903091c4f97a13cf26c6a"


def observation(refill, machine, path, replay=None):
    raw = path.read_bytes()
    generator = json.loads((refill / "proof/refill-report.json").read_bytes())["machine"]
    inputs = {key: generator[key] for key in ("setup", "body", "table")}
    inputs.update({key: machine[key] for key in ("start", "words")})
    data = push_probe.check(inputs, json.loads(raw))
    require(push_probe._encode(data) == raw, "noncanonical push report")
    if replay is not None:
        require(raw == replay.read_bytes(), "different fresh push replay")
    push_probe.compare(data, json.loads((refill / "replay.json").read_bytes()))
    changes = push_probe.controls(inputs, data)
    paths = machine["paths"]
    synthetic = data["synthetic"]
    for key, scale in (("success_visits", 32), ("full_visits", 2)):
        expect(key, synthetic[key], [n * scale for n in paths[key]])
    expect("execution controls", [len(changes), len(data["execution_edits"])], [22, 42])
    expect("synthetic coverage", [synthetic[k] for k in (
        "success", "full", "full_by_column", "success_words", "combined_words")],
        [160, 80, [10]*8, 115, 131])
    # The retail reference uses only the absent and fully matching
    # branches. Each trace length comes from the extracted control flow.
    for case in (data, *data["edge_cases"]):
        decisions = case["decisions"]
        count = (paths["success"]["absent"] * decisions["maintenance"] +
                 paths["success"]["match"] * decisions["payment"])
        expect("instruction count", [case["instructions"], sum(case["visits"])], [count, count])
    expect("retail coverage", [data["instructions"], data["rows"], data["visited_words"],
           data["live_bytes"]], [105203052, 1000000, 113, 50000000])
    return {"rows": data["rows"], "patterns": data["scratch_patterns"], "sums": data["sums"],
            "live_bytes": data["live_bytes"], "instructions_per_pattern": data["instructions"],
            "edge_rows": [case["rows"] for case in data["edge_cases"]],
            "retail_words": data["visited_words"], "successes": synthetic["success"],
            "growth_stops": synthetic["full"], "execution_edits": data["execution_edits"],
            "changed_fields": changes, "fresh_match": replay is not None}


def proof(root, rebuilt=None, observed=None, replay=None):
    refill, out = root / "refill", root / "proof"
    image = refill / "boundary/observed/project"
    modules, machine = audit.generate(image)
    record = audit.report(refill, out, modules, machine)
    seed_archive.compare(out / "push-report.json", record)
    storage = json.loads((refill / "proof/boundary-report.json").read_bytes())["machine"]["storage"]
    helper = storage["functions"]["push_row"]
    for key in ("start", "words", "fields", "pushes"):
        expect("inherited helper " + key, machine[key], helper[key])
    controls = audit.push_image.controls(image)
    paths = machine["paths"]
    expect("helper coverage", [len(machine["words"]), len(machine["fields"]), len(machine["pushes"]),
           machine["rejected_bits"], len(controls)], [143, 18, 8, 4576, 25])
    result = {"modules": len(modules), "reports": sum(len(m["theorems"]) for m in record["modules"].values()),
              "entry": machine["start"], "words": len(machine["words"]),
              "single_bit_controls": machine["rejected_bits"], "controls": controls,
              "normal_words": paths["success_words"], "combined_words": paths["combined_words"],
              "unvisited": paths["unvisited"], "lengths": paths["success"],
              "observation": observation(refill, machine, root / "push.json", replay)}
    if observed is not None:
        fresh, other = audit.generate(observed / "project")
        require(fresh == modules and other == machine, "different push or caller")
        result["fresh_image_match"] = True
    if rebuilt is not None:
        result["identical_rebuild_files"] = caller_archive.compare_proofs(out, rebuilt)
    return result


def check(root, rebuilt=None, observed=None, generator=None, replay=None):
    count = room_archive.check_inventory(root)
    expect("bounded push evidence", seed_archive.fingerprint(root), RESULTS)
    old = prior.check(root / "refill", observed=observed, replay=generator)
    current = proof(root, rebuilt, observed, replay)
    combined = {k: current[k] + old["combined"][k] for k in ("modules", "reports")}
    expect("total coverage", combined, {"modules": 149, "reports": 567})
    return {"files": count, "source": old["source"], "combined": combined, "push": current,
            "previous_pairs": old["previous_pairs"], "boundary": old["boundary"],
            "refill": old["refill"], "study_cases": old["study_cases"],
            "object_sha256": old["object_sha256"]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    for key in ("rebuilt", "observed", "generator", "replay"):
        p.add_argument("--" + key, type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.archive, args.rebuilt, args.observed, args.generator, args.replay),
                     indent=2, sort_keys=True, allow_nan=False))
