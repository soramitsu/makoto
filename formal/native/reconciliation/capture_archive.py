#!/usr/bin/env python3
"""Check the retained driver qualification as data without executing archived tools.

Run from a trusted checkout. For a new compilation use capture_verify.py
and capture_probe.py, then pass --rebuilt and --observed for comparison.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import capture_probe, capture_verify as audit, stack_archive as prior
else:
    import capture_probe
    import capture_verify as audit
    import stack_archive as prior

require, expect, verify = audit.require, audit.expect, audit.verify
caller = prior.prior
fingerprint, compare = caller.prior.fingerprint, caller.prior.compare
RESULTS = "c6c294896faf19ea8095ed7c98b56e8f7ba135286e89292c182d639a566de9b8"


def proof(previous, out):
    modules, machine = audit.generate(previous)
    inherited = set(verify.inventory(previous / "proof"))
    new = {n + "." + ext for n in modules for ext in ("lean", "olean", "log")}
    require(not inherited.intersection(new), "driver shadows a qualified module")
    require(set(verify.inventory(out)) == inherited | new | {"capture-report.json"}, "driver proof inventory")
    record = audit.report(previous, out, modules, machine)
    compare(out / "capture-report.json", record)
    counts = {"columns": len(machine["words"]),
              **{k: len(v["words"]) for k, v in machine["growth"].items()},
              **{k: len(machine["main"][k]) for k in ("setup", "dispatch")}}
    expect("instruction edits", machine["rejected_bits"], {k: n * 32 for k, n in counts.items()})
    return {"modules": len(modules), "reports": sum(len(m["theorems"]) for m in record["modules"].values()),
            "words": sum(counts.values()), "word_counts": counts,
            "receipt_bytes": machine["receipts"]["bytes"],
            "closure": hex(machine["main"]["method"]), "rebased_slots": len(machine["vtables"]["rebases"]),
            "rejected_bits": machine["rejected_bits"], "image_sha256": machine["files"]["measure"]}


def observation(previous, path, independent=False, fresh=None):
    data = capture_probe.check(audit.run_path(previous), json.loads(path.read_bytes()), independent)
    compare(path, data)
    retail, edges = data["retail"], data["edges"]
    expect("final capacity", retail["capacities"], [1048576] * 8)
    expected = {(i, code) for i in (65534, 65535, 65536, 999999) for code in (1, 2, 3)}
    seen = set()
    for item in data["refusals"]:
        key = (item["index"], item["code"])
        require(key in expected and key not in seen, "wrong refusal case")
        seen.add(key)
        expect("refusal local count and retry",
               [item["lo"] + item["accepted"], item["retry_accepted"], item["retry_code"]],
               [key[0], 0, key[1]])
    require(seen == expected, "missing refusal case")
    changes = data["defects"]
    edits = {(case["index"], case["defect"]) for case in changes["refusals"]}
    expect("generated defects", sorted(edits), [(i, d) for i in (0, 48) for d in range(13)])
    expect("unchanged valid payments", sorted(case["defect"] for case in changes["noops"]), [9, 10])
    if fresh is not None:
        require(fresh.read_bytes() == path.read_bytes(), "different fresh probe")
    return {"retail_rows": retail["rows"], "live_bytes": retail["bytes"], "retail_totals": retail["sums"],
            "kernel_object_sha256": data["kernel_object_sha256"], "capacities": retail["capacities"],
            "growth_checks": len(data["growth_rows_byte_capacity_word_capacity"]),
            "additional_receipts": edges["rows"], "outcomes": edges["outcomes"],
            "defect_refusals": len(edits), "unchanged_payments": len(changes["noops"]),
            "refusals_and_retries": len(seen), "independent": independent, "fresh_match": fresh is not None}


def check(root, independent=False, fresh=None, observed=None):
    count = caller.prior.delta_archive.room_archive.check_inventory(root)
    expect("retained driver qualification", fingerprint(root), RESULTS)
    previous = root / "stack"
    base = prior.check(previous, independent)
    current = proof(previous, root / "proof")
    combined = {k: base["combined"][k] + current[k] for k in ("modules", "reports")}
    expect("combined proof", combined, {"modules": 98, "reports": 376})
    result = {"files": count, "combined": combined, "source": base["source"], "driver": current,
              "observation": observation(previous, root / "probe.json", independent, observed),
              "previous_pairs": base["timing"]["pairs"], "previous_correctness": base["correctness"]}
    if fresh is not None:
        result["identical_rebuild_files"] = caller.compare_proofs(root / "proof", fresh)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--independent", action="store_true", help="regenerate the retail suite and earlier seeds")
    parser.add_argument("--rebuilt", type=Path, help="new proof directory from capture_verify.py")
    parser.add_argument("--observed", type=Path, help="fresh JSON output of capture_probe.py")
    args = parser.parse_args()
    print(json.dumps(check(args.archive, args.independent, args.rebuilt, args.observed),
                     indent=2, sort_keys=True, allow_nan=False))
