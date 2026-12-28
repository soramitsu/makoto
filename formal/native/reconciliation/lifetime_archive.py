#!/usr/bin/env python3
"""Read a retained proof series using local Makoto checks and independent probes.

The default stage is lifetime. Earlier stages accept their original rebuild
and observation paths. No executable or recipe is read from the archive.
"""
import argparse
import json
from pathlib import Path
import sys

if __package__:
    from . import boundary_alloc, bridge_probe, caller_archive as caller, capture_probe
    from . import lifetime_probe, projection_verify as audit, push_probe, refill_probe
    from . import room_archive, seed_probe, stack_archive
else:
    import boundary_alloc
    import bridge_probe
    import caller_archive as caller
    import capture_probe
    import lifetime_probe
    import projection_verify as audit
    import push_probe
    import refill_probe
    import room_archive
    import seed_probe
    import stack_archive

BENCH = Path(__file__).resolve().parents[3] / "crates/makoto-cgen/benchmarks/reconciliation"
sys.path.insert(0, str(BENCH))
import projection
sys.path.pop(0)

require, expect = audit.require, audit.expect
fingerprint, compare = caller.prior.fingerprint, caller.prior.compare
ARCHIVES = json.loads((audit.SERIES / "archives.json").read_bytes())


def capture_observation(previous, path, independent=False, fresh=None):
    data = capture_probe.check(audit.capture_path(previous), json.loads(path.read_bytes()), independent)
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


def seed_observation(previous, path, driver, earlier, independent=False, fresh=None):
    raw = path.read_bytes()
    data = seed_probe.check(audit.seed_path(previous), json.loads(raw), independent)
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


def study(root, source, observed):
    seeded = root / "seeded"
    run = audit.seed_path(seeded / "capture")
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


def boundary_observation(previous, observed):
    files = audit.verify.inventory(observed)
    expect("observation files", sorted(files), ["allocation.json", "observation.json", "project"])
    expected = boundary_alloc.expected(audit.run_path(previous))
    require((observed / "allocation.json").read_bytes() == projection.encode(expected),
            "changed allocation report")
    require((observed / "observation.json").read_bytes() == (previous / "study/observation.json").read_bytes(),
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


def refill_observation(boundary, machine, path, replay=None):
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


def push_observation(refill, machine, path, replay=None):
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


def run_path(root):
    return root / "push/refill/boundary/projection/seeded/capture/stack/caller/arm/validation/delta-run"


def bridge_observation(root, machine, compiled=None):
    run = run_path(root)
    raw = (root / "bridge.json").read_bytes()
    report = bridge_probe.expected(run)
    bridge_probe._compare(report, raw)
    if compiled is not None:
        require(compiled.read_bytes() == raw, "different compiled observation")
    for name, sha in machine["normalized"].items():
        expect(name + " relocation", report["instructions"][name]["normalized_sha256"], sha)
    controls = bridge_probe.controls(run, report)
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
            "fresh_match": compiled is not None, "sha256": bridge_probe.digest(raw)}


def lifetime_observation(root, drops=None):
    run = run_path(root / "bridge")
    raw = (root / "lifetime.json").read_bytes()
    report = lifetime_probe.expected(run)
    lifetime_probe._compare(report, raw)
    if drops is not None:
        require(drops.read_bytes() == raw, "different release observation")
    controls = lifetime_probe.controls(run, report)
    expect("changed fields", len(controls["changed_fields"]), 14)
    expect("capacity masks", [p["drops"] for p in report["profiles"].values()], [256]*5)
    expect("batch cases", len(report["batches"]), 16)
    totals = report["all_drops"]
    expect("ownership checks", [totals[k] for k in ("drops", "releases", "zero_length_releases",
           "released_bytes", "live_bytes", "rejected_changes")],
           [1296, 5248, 2176, 16716200, 11625850, 26245])
    return {**{k: v for k, v in report.items() if k != "batches"}, "controls": controls,
            "fresh_match": drops is not None, "sha256": lifetime_probe.digest(raw)}


def parent(stage, root):
    earlier = audit.PLAN[stage]["parent"]
    return earlier, root / ("seeded" if earlier == "seed" else earlier)


def linked_image(stage, root):
    while stage != "boundary":
        stage, root = parent(stage, root)
    return root / "observed/project"


def extension(stage, previous, out, prior, image=None):
    modules, machine = audit.generate(stage, image, previous)
    if stage in ("capture", "seed"):
        inherited = set(audit.verify.inventory(previous / "proof"))
        new = {n + "." + ext for n in modules for ext in ("lean", "olean", "log")}
        require(inherited.isdisjoint(new), "shadows a qualified module")
        require(set(audit.verify.inventory(out)) == inherited | new | {stage + "-report.json"},
                "driver proof inventory" if stage == "capture" else "generator proof inventory")
    record = audit.report(previous, out, modules, machine, stage=stage)
    compare(out / (stage + "-report.json"), record)
    controls = audit.IMAGES[stage].controls(image) if stage in audit.IMAGES else None
    request = dict(prior=prior, expected=ARCHIVES[stage]["combined"], modules=record["modules"],
                   machine=machine, controls=controls)
    current = json.loads(audit.native("coverage", stage, request))
    if controls is not None:
        current["controls"] = controls
    return current, modules, machine


def driver(machine):
    counts = {"columns": len(machine["words"]),
              **{k: len(v["words"]) for k, v in machine["growth"].items()},
              **{k: len(machine["main"][k]) for k in ("setup", "dispatch")}}
    return {"words": sum(counts.values()), "word_counts": counts,
            "receipt_bytes": machine["receipts"]["bytes"],
            "closure": hex(machine["main"]["method"]), "rebased_slots": len(machine["vtables"]["rebases"]),
            "rejected_bits": machine["rejected_bits"], "image_sha256": machine["files"]["measure"]}


def generator(machine):
    return {"words": len(machine["words"]), "table_lanes": len(machine["table"]),
            "rejected_bits": machine["rejected_bits"], "rejected_data_bits": machine["rejected_data_bits"],
            "image_sha256": machine["image_sha256"], "entry": machine["start"],
            "exit": machine["end"], "seed": machine["seed"]}


def linked(stage, root, previous, current, machine, replay):
    if stage == "refill":
        coverage = {k: len(machine[k]) for k in ("setup", "body", "table")}
        coverage.update({k: machine[k] for k in ("rejected_bits", "rejected_data_bits")})
        current.update(coverage=coverage,
                       observation=refill_observation(previous, machine, root / "replay.json", replay))
    elif stage == "push":
        storage = json.loads((previous / "proof/boundary-report.json").read_bytes())["machine"]["storage"]
        helper = storage["functions"]["push_row"]
        for key in ("start", "words", "fields", "pushes"):
            expect("inherited helper " + key, machine[key], helper[key])
        paths = machine["paths"]
        current.update(entry=machine["start"], words=len(machine["words"]),
                       single_bit_controls=machine["rejected_bits"], normal_words=paths["success_words"],
                       combined_words=paths["combined_words"], unvisited=paths["unvisited"],
                       lengths=paths["success"], observation=push_observation(previous, machine, root / "push.json", replay))
    elif stage == "bridge":
        current.update(machine=machine, observation=bridge_observation(root, machine, replay))
    elif stage == "lifetime":
        current.update(machine=machine, observation=lifetime_observation(root, replay))


def check(root, rebuilt=None, observed=None, generator_report=None, replay=None, compiled=None, drops=None,
          *, stage="lifetime", independent=False):
    pending = []
    at, folder = stage, root
    while at != "stack":
        count = room_archive.check_inventory(folder)
        expect(at + " evidence", fingerprint(folder), ARCHIVES[at]["fingerprint"])
        pending.append((at, folder, count))
        at, folder = parent(at, folder)
    old = stack_archive.check(folder, independent)
    reports = {"refill": replay if stage == "refill" else generator_report,
               "push": replay, "bridge": compiled, "lifetime": drops}
    for at, folder, count in reversed(pending):
        _, previous = parent(at, folder)
        out = folder / "proof"
        image = linked_image(at, folder) if at in ("boundary", *audit.IMAGES) else None
        current, modules, machine = extension(at, previous, out, old["combined"], image)
        fresh = observed if at == stage else None
        result = dict(files=count, combined=ARCHIVES[at]["combined"], source=old["source"])
        if at == "capture":
            current.update(driver(machine))
            result.update(driver=current, previous_pairs=old["timing"]["pairs"],
                          previous_correctness=old["correctness"],
                          observation=capture_observation(previous, folder / "probe.json", independent, fresh))
        else:
            result["previous_pairs"] = old["previous_pairs"]
        if at == "seed":
            current.update(generator(machine))
            expect("capture image", current["image_sha256"], old["driver"]["image_sha256"])
            data = seed_observation(previous, folder / "probe.json", current, old["observation"], independent, fresh)
            result.update(generator=current, previous_correctness=old["previous_correctness"],
                          previous_probe=old["observation"], observation=data)
        elif at == "projection":
            result.update(projection=current, study=study(folder, old["observation"], fresh),
                          load=json.loads((folder / "load.json").read_bytes()))
        elif at == "boundary":
            digest, allocation = boundary_observation(previous, folder / "observed")
            edits = {"caller": machine["caller_rejected_bits"],
                     "storage": sum(machine["storage"]["rejected_bits"].values()),
                     "retry": sum(machine["retry"]["rejected_bits"].values())}
            current.update(project_sha256=digest, allocation=allocation, single_bit_controls=edits)
            if observed is not None:
                sha, newer = boundary_observation(previous, observed)
                expect("fresh allocation and projection", newer, allocation)
                current["fresh"] = dict(project_sha256=sha, identical_file=sha == digest,
                                        matched_sections=len(machine["sections"]))
            result.update(boundary=current, projection=old["projection"], study_cases=old["study"]["cases"],
                          object_sha256=old["study"]["object_sha256"])
        elif at in audit.IMAGES:
            linked(at, folder, previous, current, machine, reports[at])
            result = {**old, **result, at: current}
            if at == "refill":
                del result["projection"]
        if image is not None and observed is not None:
            other, details = audit.generate(at, observed / "project", previous)
            require(other == modules and details == machine, "different fresh " + at + " image")
            if at != "boundary":
                current["fresh_image_match"] = True
        if at == stage and rebuilt is not None:
            if at == "lifetime":
                audit.separate_rebuild(folder, rebuilt)
            item = result if image is None else current
            item["identical_rebuild_files"] = caller.compare_proofs(out, rebuilt)
        old = result
    return old


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", choices=ARCHIVES, default="lifetime")
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--independent", action="store_true", help="regenerate the retail suite and earlier seeds")
    for key in ("rebuilt", "observed", "generator", "replay", "compiled", "drops"):
        p.add_argument("--" + key, type=Path)
    args = p.parse_args()
    order = list(ARCHIVES)
    for option, first in (("replay", "refill"), ("generator", "push"), ("compiled", "bridge"), ("drops", "lifetime")):
        if getattr(args, option) is not None and order.index(args.stage) < order.index(first):
            p.error("--" + option + " requires stage " + first + " or later")
    if args.independent and args.stage not in ("capture", "seed"):
        p.error("--independent requires capture or seed")
    print(json.dumps(check(args.archive, args.rebuilt, args.observed, args.generator, args.replay,
                           args.compiled, args.drops, stage=args.stage, independent=args.independent),
                     indent=2, sort_keys=True, allow_nan=False))
