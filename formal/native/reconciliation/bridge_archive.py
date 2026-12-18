#!/usr/bin/env python3
"""Read the shared-memory qualification with locally trusted audit code.

The archive is input data. For a fresh check supply the local proof
rebuild, boundary observer directory and three new execution reports.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import bridge_probe as probe, bridge_verify as audit, push_archive as prior
else:
    import bridge_probe as probe
    import bridge_verify as audit
    import push_archive as prior

require, expect = prior.require, prior.expect
caller_archive, room_archive, seed_archive = prior.caller_archive, prior.room_archive, prior.seed_archive
RESULTS = "7ef09c7db63a2585ff21e072d66d29577598ea0829f103d371dfed39fe614e25"


def run_path(root):
    return root / "push/refill/boundary/projection/seeded/capture/stack/caller/arm/validation/delta-run"


def observation(root, machine, compiled=None):
    run = run_path(root)
    raw = (root / "bridge.json").read_bytes()
    report = probe.expected(run)
    probe._compare(report, raw)
    if compiled is not None:
        require(compiled.read_bytes() == raw, "different compiled observation")
    for name, sha in machine["normalized"].items():
        expect(name + " relocation", report["instructions"][name]["normalized_sha256"], sha)
    controls = probe.controls(run, report)
    expect("bit changes", controls["single_bit_edits"], {"adapter": 2464, "kernel": 11328})
    expect("observation changes", len(controls["changed_fields"]), 23)
    expect("initial cases", report["outcomes_by_code"], [35, 18, 9, 9, 18, 45, 18, 13])
    expect("refusals", [report["retries"][k] for k in ("cases", "calls", "accepted")], [117, 117, 0])
    expect("successes", [report["splits"][k] for k in ("cases", "calls")], [35, 70])
    expect("combined calls", report["all_calls"], {
        "accepted": 1510479, "calls": 352, "cases": 165, "continuation_edits": 2280,
        "outcomes_by_code": [105, 36, 18, 18, 36, 90, 36, 13],
        "reserved_bytes": 328115250, "tail_bytes": 108950,
    })
    return {**{k: v for k, v in report.items() if k != "cases"}, "controls": controls,
            "fresh_match": compiled is not None, "sha256": probe.digest(raw)}


def proof(root, rebuilt=None, observed=None, compiled=None):
    push, out = root / "push", root / "proof"
    image = push / "refill/boundary/observed/project"
    modules, machine = audit.generate(image)
    record = audit.report(push, out, modules, machine)
    seed_archive.compare(out / "bridge-report.json", record)
    controls = audit.bridge_image.controls(image)
    expect("caller coverage", [machine["coverage"]["unique"], len(machine["direct_calls"]),
           len(machine["branches"]), len(controls)], [290, 13, 19, 61])
    result = {"modules": len(modules), "reports": sum(len(m["theorems"]) for m in record["modules"].values()),
              "machine": machine, "controls": controls, "observation": observation(root, machine, compiled)}
    if observed is not None:
        fresh, other = audit.generate(observed / "project")
        require(fresh == modules and other == machine, "different caller, adapter or batch")
        result["fresh_image_match"] = True
    if rebuilt is not None:
        result["identical_rebuild_files"] = caller_archive.compare_proofs(out, rebuilt)
    return result


def check(root, rebuilt=None, observed=None, generator=None, replay=None, compiled=None):
    count = room_archive.check_inventory(root)
    expect("bounded caller evidence", seed_archive.fingerprint(root), RESULTS)
    old = prior.check(root / "push", observed=observed, generator=generator, replay=replay)
    current = proof(root, rebuilt, observed, compiled)
    combined = {k: current[k] + old["combined"][k] for k in ("modules", "reports")}
    expect("total coverage", combined, {"modules": 166, "reports": 642})
    return {**old, "files": count, "combined": combined, "bridge": current}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    for key in ("rebuilt", "observed", "generator", "replay", "compiled"):
        p.add_argument("--" + key, type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.archive, args.rebuilt, args.observed, args.generator, args.replay,
                           args.compiled), indent=2, sort_keys=True, allow_nan=False))
