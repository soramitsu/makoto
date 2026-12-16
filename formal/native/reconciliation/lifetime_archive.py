#!/usr/bin/env python3
"""Read a Columns destructor qualification with trusted local audit code.

The original image, instrumented transcript and prior evidence are data.
Use --observed for a fresh relink and --drops for a fresh instrumented run.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import bridge_archive as prior, lifetime_probe as probe, lifetime_verify as audit
else:
    import bridge_archive as prior
    import lifetime_probe as probe
    import lifetime_verify as audit

require, expect = prior.require, prior.expect
caller_archive, room_archive, seed_archive = prior.caller_archive, prior.room_archive, prior.seed_archive
RESULTS = "8060244f36b56b3b545d7ac458287676a5528e6f933147ab87701bd2ac8474e1"


def observation(root, drops=None):
    run = prior.run_path(root / "bridge")
    raw = (root / "lifetime.json").read_bytes()
    report = probe.expected(run)
    probe._compare(report, raw)
    if drops is not None:
        require(drops.read_bytes() == raw, "different release observation")
    controls = probe.controls(run, report)
    expect("changed fields", len(controls["changed_fields"]), 14)
    expect("capacity masks", [p["drops"] for p in report["profiles"].values()], [256]*5)
    expect("batch cases", len(report["batches"]), 16)
    totals = report["all_drops"]
    expect("ownership checks", [totals[k] for k in ("drops", "releases", "zero_length_releases",
           "released_bytes", "live_bytes", "rejected_changes")],
           [1296, 5248, 2176, 16716200, 11625850, 26245])
    return {**{k: v for k, v in report.items() if k != "batches"}, "controls": controls,
            "fresh_match": drops is not None, "sha256": probe.digest(raw)}


def proof(root, rebuilt=None, observed=None, drops=None):
    bridge, out = root / "bridge", root / "proof"
    image = bridge / "push/refill/boundary/observed/project"
    modules, machine = audit.generate(image)
    record = audit.report(bridge, out, modules, machine)
    seed_archive.compare(out / "lifetime-report.json", record)
    controls = audit.lifetime_image.controls(image)
    expect("instruction mutations", machine["rejected_bits"],
           {"destructor": 1312, "incoming": 192, "failure": 352, "prologue": 192,
            "free": 192, "binder": 192})
    expect("destructor controls", len(controls), 123)
    execution = machine["execution"]
    visits = execution["visits"]
    expect("execution coverage", [execution[k] for k in ("masks_per_site", "cases", "body_instructions",
           "header_reads", "frees", "tail_calls", "direct_returns")],
           [256, 1024, 31232, 12288, 4096, 512, 512])
    require(len(visits) == 41 and all(visits) and sum(visits) == execution["body_instructions"],
            "missing destructor instruction")
    result = {"modules": len(modules), "reports": sum(len(m["theorems"]) for m in record["modules"].values()),
              "machine": machine, "controls": controls, "observation": observation(root, drops)}
    if observed is not None:
        fresh, other = audit.generate(observed / "project")
        require(fresh == modules and other == machine, "different linked destructor")
        result["fresh_image_match"] = True
    if rebuilt is not None:
        audit.separate_rebuild(root, rebuilt)
        result["identical_rebuild_files"] = caller_archive.compare_proofs(out, rebuilt)
    return result


def check(root, rebuilt=None, observed=None, generator=None, replay=None, compiled=None, drops=None):
    count = room_archive.check_inventory(root)
    expect("destructor evidence", seed_archive.fingerprint(root), RESULTS)
    old = prior.check(root / "bridge", observed=observed, generator=generator, replay=replay, compiled=compiled)
    current = proof(root, rebuilt, observed, drops)
    combined = {k: current[k] + old["combined"][k] for k in ("modules", "reports")}
    expect("total coverage", combined, {"modules": 188, "reports": 738})
    return {**old, "files": count, "combined": combined, "lifetime": current}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    for key in ("rebuilt", "observed", "generator", "replay", "compiled", "drops"):
        p.add_argument("--" + key, type=Path)
    args = p.parse_args()
    print(json.dumps(check(args.archive, args.rebuilt, args.observed, args.generator, args.replay,
                           args.compiled, args.drops), indent=2, sort_keys=True, allow_nan=False))
