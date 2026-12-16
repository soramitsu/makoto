#!/usr/bin/env python3
"""Validate the retained bounded-control evidence as data.

Use a trusted local checkout. Supply --observed and --rebuilt to
compare a separate fresh relink, allocator observation and proof build.
"""
import argparse
import json
from pathlib import Path

if __package__:
    from . import boundary_alloc, boundary_verify as audit, caller_archive, projection_archive as prior, room_archive
else:
    import boundary_alloc
    import boundary_verify as audit
    import caller_archive
    import projection_archive as prior
    import room_archive

require, expect = prior.require, prior.expect
RESULTS = "a577b00576841771871a71b7381d41514df426bb0c834920fa3471ef155a181a"


def observation(projection, observed):
    files = audit.verify.inventory(observed)
    expect("observation files", sorted(files), ["allocation.json", "observation.json", "project"])
    expected = boundary_alloc.expected(audit.run_path(projection))
    require((observed / "allocation.json").read_bytes() == prior.projection.encode(expected),
            "changed allocation report")
    require((observed / "observation.json").read_bytes() == (projection / "study/observation.json").read_bytes(),
            "different projection observation")
    cases = expected["cases"]
    failures = [case for case in cases if case["fail_on_request"] and case["requests"]]
    expect("allocation coverage", [len(cases), len(failures), sum(c["released"] for c in failures),
           expected["max_peak_requested_bytes"]], [52, 32, 112, 3276750])
    summary = {"cases": len(cases), "null_returns": len(failures),
               "released_before_error": sum(c["released"] for c in failures),
               "max_requested_payload": expected["max_peak_requested_bytes"],
               "observed_sha256": files["observation.json"], "allocation_sha256": files["allocation.json"]}
    return files["project"], summary


def proof(root, rebuilt=None, observed=None):
    projection, out = root / "projection", root / "proof"
    digest, allocation = observation(projection, root / "observed")
    modules, machine = audit.generate(projection, root / "observed/project")
    record = audit.report(projection, out, modules, machine)
    prior.prior.compare(out / "boundary-report.json", record)
    edits = {"caller": machine["caller_rejected_bits"],
             "storage": sum(machine["storage"]["rejected_bits"].values()),
             "retry": sum(machine["retry"]["rejected_bits"].values())}
    expect("mutations", edits, {"caller": 9280, "storage": 17056, "retry": 20928})
    expect("adapter calls", machine["retry"]["adapter_calls"], [318, 675])
    result = {"modules": len(modules), "reports": sum(len(m["theorems"]) for m in record["modules"].values()),
              "project_sha256": digest, "allocation": allocation, "single_bit_controls": edits}
    if observed is not None:
        fresh, report = observation(projection, observed)
        expect("fresh allocation and projection", report, allocation)
        other_modules, other_machine = audit.generate(projection, observed / "project")
        require(other_modules == modules and other_machine == machine, "changed caller or file-backed sections")
        result["fresh"] = {"project_sha256": fresh, "identical_file": fresh == digest,
                           "matched_sections": len(machine["sections"])}
    if rebuilt is not None:
        result["identical_rebuild_files"] = caller_archive.compare_proofs(out, rebuilt)
    return result


def check(root, rebuilt=None, observed=None):
    count = room_archive.check_inventory(root)
    expect("bounded control evidence", prior.prior.fingerprint(root), RESULTS)
    old = prior.check(root / "projection")
    current = proof(root, rebuilt, observed)
    combined = {k: current[k] + old["combined"][k] for k in ("modules", "reports")}
    expect("total coverage", combined, {"modules": 128, "reports": 491})
    return {"files": count, "source": old["source"], "combined": combined, "boundary": current,
            "previous_pairs": old["previous_pairs"], "projection": old["projection"],
            "study_cases": old["study"]["cases"], "object_sha256": old["study"]["object_sha256"]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--rebuilt", type=Path, help="trusted new build by boundary_verify.py")
    p.add_argument("--observed", type=Path, help="fresh output directory of boundary_probe.py")
    args = p.parse_args()
    print(json.dumps(check(args.archive, args.rebuilt, args.observed), indent=2, sort_keys=True,
                     allow_nan=False))
