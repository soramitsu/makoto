#!/usr/bin/env python3
"""Read a retained proof series using local Makoto checks and independent probes.

The default stage is lifetime. Earlier stages accept their original rebuild
and observation paths. No executable or recipe is read from the archive.
"""
import argparse
import json
import os
import shutil
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

if __package__:
    from . import arm
else:
    import arm

BENCH = Path(__file__).resolve().parents[3] / "crates/makoto-cgen/benchmarks/reconciliation"
sys.path.insert(0, str(BENCH))
import projection
sys.path.pop(0)

require, checker_path = arm.require, arm.checker_path
HERE = Path(__file__).resolve().parent
SERIES = HERE / "proof_series"
PLAN = json.loads((SERIES / "modules.json").read_bytes())
IMAGES = ("refill", "push", "bridge", "lifetime")
RUN = "caller/arm/validation/delta-run"
ARCHIVES = json.loads((SERIES / "archives.json").read_bytes())
SEED = "reconciliation/seed_words"
CAPTURE = "reconciliation/capture_rows"
INPUTS = "reconciliation/projection_inputs"


def inventory(path):
    return json.loads(arm.run_checker("reconciliation/baseline_checks", ["archive-tree", path, path], ()))


def expect(label, actual, expected):
    require(arm.encoded(actual) == arm.encoded(expected), "reconciliation " + label + " changed")


def proof_bytes(record):
    return (json.dumps(record, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def compare(path, record):
    require(path.read_bytes() == proof_bytes(record), "changed data in " + path.name)


def compare_proofs(retained, fresh):
    return int(arm.run_checker("reconciliation/stack_checks", ["archive-rebuild", retained, fresh], ()))


def image_tools(stage, controls=False):
    packages = {"PROOF_SERIES": "reconciliation/proof_series"}
    if stage != "projection":
        packages["MAKOTO_IMAGE_READER"] = "image"
        names = ["measured_code"] if stage in ("capture", "seed") else ["boundary_bindings"]
        if stage == "capture" and controls:
            names.append("capture_rows")
        if stage == "boundary" and not controls:
            names.extend(["bounded_words", "timed_closure"])
        if stage == "lifetime":
            names.extend(["acquire_words", "lifetime_words"])
        packages.update({name.upper(): "reconciliation/" + name for name in names})
    return dict(os.environ, **{key: str(checker_path(name)) for key, name in packages.items()})


def image_record(stage, path, *, controls=False):
    if stage in ("capture", "seed"):
        command = [HERE / "measured_image.sh", stage, "--run", path]
    else:
        require(stage in ("boundary", *IMAGES), "unknown linked image stage")
        command = [HERE / (stage + "_image.sh"), "--image", path]
    if controls:
        command.append("--controls")
    result = subprocess.run(["bash", *command], env=image_tools(stage, controls), capture_output=True)
    require(not result.returncode, result.stderr.decode().strip() or "invalid image")
    data = json.loads(result.stdout)
    return data["controls"] if controls and stage in ("seed", *IMAGES) else data


def generated(stage, image, previous):
    with TemporaryDirectory(prefix="projection-inputs-") as temp:
        dest = Path(temp) / "inputs"
        command = ["bash", HERE / "projection_verify.sh", "--emit", "--stage", stage,
                   "--archive", previous, "--output", dest]
        if image is not None:
            command.extend(["--image", image])
        result = subprocess.run(command, env=image_tools(stage), capture_output=True)
        require(not result.returncode, result.stderr.decode().strip() or "invalid proof observations")
        sources = json.loads((dest / "sources").read_bytes())
        return {k: v.encode() for k, v in sources.items()}, json.loads((dest / "machine").read_bytes())


def proof_record(previous, out, modules, machine, *, stage):
    sources = {name: text.decode() for name, text in modules.items()}
    try:
        return json.loads(arm.run_checker(
            "reconciliation/proof_series", ["inspect", stage, SERIES / "modules.json", previous / "proof", out],
            [arm.encoded(sources), arm.encoded(machine)]))
    except ValueError as exc:
        require(False, f"{stage} report: {exc}")


def observer(stage, run, *args):
    reader = {"boundary": "boundary_words", "bridge": "bridge_calls", "lifetime": "lifetime_events"}[stage]
    env = dict(os.environ, CAPTURE_ROWS=str(checker_path(CAPTURE)),
               PROJECTION_INPUTS=str(checker_path(INPUTS)))
    env[reader.upper()] = str(checker_path("reconciliation/" + reader))
    if stage == "bridge":
        env["MAKOTO_IMAGE_READER"] = str(checker_path("image"))
    command = ["bash", HERE / (stage + "_probe.sh"), "--run", run, *args]
    result = subprocess.run(command, env=env, capture_output=True)
    require(result.returncode == 0, result.stderr.decode().strip() or "invalid " + stage + " observation")
    return json.loads(result.stdout)


def measured(stage, run, path, independent=False, *, controls=False):
    env = dict(os.environ)
    if stage == "seed":
        env.update(MAKOTO_IMAGE_READER=str(checker_path("image")),
                   SEED_WORDS=str(checker_path(SEED)))
    else:
        require(stage == "capture", "unknown measured probe")
        env.update(CAPTURE_ROWS=str(checker_path(CAPTURE)))
    command = ["bash", HERE / (stage + "_probe.sh"), "--run", run, "--report", path,
               "--labels" if controls else "--checked"]
    if independent:
        command.append("--independent")
    result = subprocess.run(command, env=env, capture_output=True)
    require(result.returncode == 0, result.stderr.decode().strip() or "invalid " + stage + " probe")
    return json.loads(result.stdout)


def repeated(fresh, raw, what):
    """Read the record of a Makoto driver run that repeated a retained report.

    The probe writes it only after the driver reproduced the transcript behind
    that report with the pinned kernel object. For the capture stage that
    excludes the layout and capacity numbers of the retired Rust caller.
    """
    fields = ("archived_report_sha256", "driver_sha256", "kernel_object_sha256", "transcript_sha256")
    record = json.loads(fresh.read_bytes())
    require(isinstance(record, dict) and sorted(record) == list(fields) and all(
        isinstance(value, str) and len(value) == 64 and not value.strip("0123456789abcdef")
        for value in record.values()), what)
    require(record["archived_report_sha256"] == projection.digest(raw)
            and record["kernel_object_sha256"] == projection.toolchain()["kernel_object_sha256"], what)
    return record


def capture_observation(previous, path, independent=False, fresh=None):
    data = measured("capture", previous / RUN, path, independent)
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
        repeated(fresh, path.read_bytes(), "different fresh probe")
    return {"retail_rows": retail["rows"], "live_bytes": retail["bytes"], "retail_totals": retail["sums"],
            "kernel_object_sha256": data["kernel_object_sha256"], "capacities": retail["capacities"],
            "growth_checks": len(data["growth_rows_byte_capacity_word_capacity"]),
            "additional_receipts": edges["rows"], "outcomes": edges["outcomes"],
            "defect_refusals": len(edits), "unchanged_payments": len(changes["noops"]),
            "refusals_and_retries": len(seen), "independent": independent, "fresh_match": fresh is not None}


def seed_observation(previous, path, driver, earlier, independent=False, fresh=None):
    raw = path.read_bytes()
    data = measured("seed", previous / "stack" / RUN, path, independent)
    require(proof_bytes(data) == raw, "noncanonical generator report")
    expect("measured generator", [data["seed"], data["exit"], data["image_sha256"], data["words"]],
           [driver["seed"], driver["exit"], driver["image_sha256"], driver["words"]])
    expect("capture results", [data["rows"], data["sums"]], [earlier["retail_rows"], earlier["retail_totals"]])
    visits, paths = data["visits"], data["decisions"]
    expect("generation counts", [len(visits), sum(visits), visits[90], visits[87], visits[37], visits[97],
           visits[118], visits[117], data["draws"], data["remaining"], data["cursor"]],
           [driver["words"], data["instructions"], data["rows"], data["rows"], paths["payment"],
            paths["maintenance"], paths["waiver"], paths["waiver"], 3*data["rows"]+paths["waiver"],
            0, 0x200000 + 160*data["rows"] + 122])
    expect("receipt kinds", [paths["maintenance"], paths["payment"]], [data["sums"][0], data["sums"][4]])
    if fresh is not None:
        require(arm.run_checker(SEED, ["reproduces"], [raw, fresh.read_bytes()]) == b"true",
                "different fresh generator observation")
    return {**{k: v for k, v in data.items() if k != "visits"},
            "fresh_match": fresh is not None, "independent": independent}


def study(root, source, observed):
    seeded = root / "seeded"
    run = seeded / "capture/stack" / RUN
    report, clocks = projection.replay(run, root / "study", 40, independent=True)
    expect("generator sums", report["sums"], source["sums"])
    expect("workload seed", source["seed"], projection.SEED)
    expect("receipt count", source["rows"], projection.ROWS)
    if observed is not None:
        repeated(observed / "observation.json", (root / "study/observation.json").read_bytes(),
                 "different fresh projection observation")
    return {"cases": sum(report["checks"]["outcomes_by_code"]), "checks": report["checks"],
            "old_payload_capacity": report["old_payload_capacity"],
            "new_payload_capacity": report["new_payload_capacity"],
            "live_bytes": report["live_bytes"], "batches": len(report["chunks"]),
            "last_batch": report["chunks"][-1][1] - report["chunks"][-1][0],
            "object_sha256": report["object_sha256"], "sums": report["sums"],
            "fresh_match": observed is not None, "timings": clocks}


def boundary_observation(previous, observed):
    files = inventory(observed)
    expect("observation files", sorted(files), ["allocation.json", "observation.json", "project"])
    expected = observer("boundary", previous / "seeded/capture/stack" / RUN, "--expected")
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


def reject(check, reason):
    try:
        check()
    except ValueError as exc:
        require(reason in str(exc), f"unexpected failure for {reason}: {exc}")
        return 1
    raise ValueError("accepted a change to " + reason)


def changed_file(tested, path, data, check, label, reason):
    """Run a reader on a single changed file in a disposable proof copy."""
    original = path.read_bytes()
    require(data != original, "no-op control " + path.name)
    path.write_bytes(data)
    reject(check, reason)
    path.write_bytes(original)
    tested.append(label)


def capture_controls(root):
    """Apply native mutations to private Mach-O and proof observations."""
    previous, out = root / "stack", root / "proof"
    run = previous / RUN
    prior = {"modules": 78, "reports": 290}
    _, modules, machine = extension("capture", previous, out, prior)
    require(sum(machine["rejected_bits"].values()) == 8288, "instruction edit coverage")
    tested = image_record("capture", run, controls=True)
    require(len(tested) == 8, "driver image mutations")

    with TemporaryDirectory(prefix="capture-tests-") as temp:
        work = Path(temp)

        files = [*machine["files"], "manifest.json"]
        for name in files:
            shutil.copyfile(run / name, work / name)
        for name in files:
            path = work / name
            changed_file(tested, path, path.read_bytes() + b" ", lambda: image_record("capture", work), name, "changed measured")
        (work / "main.rs").unlink()
        (work / "main.rs").symlink_to((run / "main.rs").resolve())
        reject(lambda: image_record("capture", work), "missing measured file")
        tested.append("indirect source")

        tree = shutil.copytree(out, work / "proof")
        compare_proofs(out, tree)

        def report():
            return proof_record(previous, tree, modules, machine, stage="capture")

        sources = arm.encoded({name: text.decode() for name, text in modules.items()})
        plan = (SERIES / "capture.json").read_bytes()
        log = tree / "CaptureDriver.log"
        edits = json.loads(arm.run_checker(CAPTURE, ["reader"], [sources, plan, log.read_bytes()]))
        require(len(edits) == 22, "driver proof mutations")
        for filename, label, text in edits:
            require(Path(filename).name == filename, "unexpected mutation path")
            changed_file(tested, tree / filename, text.encode(), report, label, "capture report: invalid proof extension")
        record = tree / "capture-report.json"
        changed_file(tested, tree / "CaptureReceipt.olean", b"", lambda: compare(record, report()), "object", "changed data")
        changed_file(tested, log, b"", lambda: compare_proofs(out, tree), "rebuild", "different proof rebuild")
        (tree / "extra.log").touch()
        reject(lambda: extension("capture", previous, tree, prior), "driver proof inventory")
        tested.append("unexpected file")

    return {"reader_changes": tested, "rejected_bits": machine["rejected_bits"],
            "probe_changes": measured("capture", run, root / "probe.json", controls=True)}


def seed_controls(root):
    """Replay changed sources and logs on an isolated copy of the proof."""
    previous, out = root / "capture", root / "proof"

    def validate(folder):
        return extension("seed", previous, folder, ARCHIVES["capture"]["combined"])

    _, modules, machine = validate(out)
    tested = []
    with TemporaryDirectory(prefix="seed-tests-") as temp:
        tree = shutil.copytree(out, Path(temp) / "proof")

        def report():
            return proof_record(previous, tree, modules, machine, stage="seed")

        record = tree / "seed-report.json"
        baseline = report()
        compare(record, baseline)
        sources = arm.encoded({name: text.decode() for name, text in modules.items()})
        log = (tree / "SeedArithmetic.log").read_bytes()
        edits = json.loads(arm.run_checker(SEED, ["reader"], [sources, log]))
        require(len(edits) == 20, "generator source mutation coverage")
        for filename, label, text in edits:
            changed_file(tested, tree / filename, text.encode(), report, label, "seed report: invalid proof extension")

        obj = tree / "SeedImage.olean"
        data = bytearray(obj.read_bytes())
        data[-1] ^= 1
        changed_file(tested, obj, data, lambda: compare(record, report()), "object byte", "changed data in seed-report.json")
        changed_file(tested, record, record.read_bytes() + b" ", lambda: compare(record, baseline), "report bytes", "changed data")
        extra = tree / "extra.log"
        extra.touch()
        reject(lambda: validate(tree), "proof inventory")
        extra.unlink()
        obj.unlink()
        reject(lambda: validate(tree), "proof inventory")
        obj.symlink_to((out / obj.name).resolve())
        reject(lambda: validate(tree), "archive contains a symlink")
        tested.extend(["extra file", "missing object", "indirect object"])

    run = previous / "stack" / RUN
    path = root / "probe.json"
    probe = json.loads(path.read_bytes())
    compare(path, probe)
    return {"reader_changes": tested, "image_changes": image_record("seed", run, controls=True),
            "probe_changes": measured("seed", run, path, controls=True)}


def boundary_controls(root):
    """Replay changed observations through the archive's own filesystem checks."""
    prior, observed = root / "projection", root / "observed"
    boundary_observation(prior, observed)
    with TemporaryDirectory(prefix="bounded-data-") as tmp:
        dest = Path(tmp)
        for key in ("project", "allocation.json", "observation.json"):
            (dest / key).write_bytes((observed / key).read_bytes())
        allocation, obs = dest / "allocation.json", dest / "observation.json"
        raw = allocation.read_bytes()
        count = 0

        def check():
            return boundary_observation(prior, dest)

        edits = json.loads(arm.run_checker("reconciliation/boundary_bindings", ["observations"], [raw]))
        for changed in edits:
            allocation.write_bytes(projection.encode(changed))
            count += reject(check, "changed allocation report")
        allocation.write_bytes(raw + b" ")
        count += reject(check, "changed allocation report")
        allocation.write_bytes(raw)
        obs.write_bytes(obs.read_bytes()[:-1])
        count += reject(check, "different projection observation")
        obs.write_bytes((observed / "observation.json").read_bytes())
        extra = dest / "unexpected"
        extra.touch()
        count += reject(check, "observation files")
        extra.unlink()
        allocation.unlink()
        allocation.symlink_to(obs.name)
        count += reject(check, "symlink")
    bindings = image_record("boundary", observed / "project", controls=True)
    require(count == 10 and bindings == 37, "incomplete negative controls")
    return {"observations": count, "bindings": bindings}


def interpreter(mode, *inputs):
    return arm.run_checker("reconciliation/refill_words", [mode], inputs)


def packed(machine, push=False):
    native = arm.encoded(machine)
    if push:
        interpreter("push-inputs", native, (HERE / "push_probe.mkt").read_bytes())
    interpreter("inputs", native, (HERE / "refill_probe.mkt").read_bytes())


def refill_observation(boundary, machine, path, replay=None):
    raw = path.read_bytes()
    packed(machine)
    require(proof_bytes(json.loads(raw)) == raw, "noncanonical refill observation")
    # The seeded capture stores an array of receipts. Physical bytes in
    # the reused slot can differ. Compare the logical observations.
    seeded = (boundary / "projection/seeded/probe.json").read_bytes()
    columns = (boundary / "observed/observation.json").read_bytes()
    if replay is None:
        return json.loads(interpreter("archive", raw, seeded, columns))
    return json.loads(interpreter("archive-fresh", raw, seeded, columns, replay.read_bytes()))


def refill_controls(root):
    """Check the logical claims before testing the two replay file guards."""
    boundary = root / "boundary"
    machine = image_record("refill", boundary / "observed/project")
    raw = (root / "replay.json").read_bytes()
    with TemporaryDirectory(prefix="refill-data-") as tmp:
        replay, fresh = Path(tmp) / "replay.json", Path(tmp) / "fresh.json"
        replay.write_bytes(raw)
        fresh.write_bytes(raw)

        def check():
            return refill_observation(boundary, machine, replay, fresh)

        check()
        seeded = (boundary / "projection/seeded/probe.json").read_bytes()
        columns = (boundary / "observed/observation.json").read_bytes()
        count = json.loads(interpreter("cross-controls", raw, seeded, columns))
        fresh.write_bytes(raw + b" ")
        count += reject(check, "different fresh generator replay")
        fresh.write_bytes(raw)
        replay.write_bytes(raw + b" ")
        count += reject(check, "noncanonical refill observation")
        replay.write_bytes(raw)
        check()
    require(count == 13, "incomplete refill controls")
    return {"cross_checks": count}


def push_observation(refill, machine, path, replay=None):
    raw = path.read_bytes()
    generator = json.loads((refill / "proof/refill-report.json").read_bytes())["machine"]
    inputs = {key: generator[key] for key in ("setup", "body", "table")}
    inputs.update({key: machine[key] for key in ("start", "words")})
    packed(inputs, push=True)
    prior = (refill / "replay.json").read_bytes()
    paths = arm.encoded(machine["paths"])
    if replay is None:
        return json.loads(interpreter("push-archive", raw, prior, paths))
    return json.loads(interpreter("push-archive-fresh", raw, prior, paths, replay.read_bytes()))


def push_controls(root):
    """Bind both independent image walks before changing the observations."""
    image = root / "refill/boundary/observed/project"
    machine = image_record("refill", image)
    symbols = (HERE / "projection_inputs/push.json").read_bytes()
    code = arm.run_checker("image", ["code"], [image.read_bytes(), symbols])
    machine.update(json.loads(arm.run_checker(INPUTS, ["push"], [code])))
    decoded = image_record("push", image)
    require(all(machine[k] == decoded[k] for k in ("start", "words")), "different push program")
    packed(machine, push=True)
    report = (root / "push.json").read_bytes()
    prior = (root / "refill/replay.json").read_bytes()
    interpreter("push-summary", report)
    interpreter("summary", prior)
    edits = json.loads(interpreter("push-images", arm.encoded(machine)))
    for reason, changed in edits:
        reject(lambda: packed(changed, push=True), reason)
    counts = dict(comparisons=json.loads(interpreter("push-compare-controls", report, prior)),
                  visits=json.loads(interpreter("push-visits", report, arm.encoded(decoded["paths"]))),
                  inputs=len(edits))
    require(counts == {"comparisons": 55, "inputs": 5, "visits": 286}, "incomplete push controls")
    return counts


def run_path(root):
    return root / "push/refill/boundary/projection/seeded/capture/stack/caller/arm/validation/delta-run"


def bridge_controls(root):
    return observer("bridge", run_path(root), "--report", root / "bridge.json", "--audit")


def bridge_observation(root, machine, compiled=None):
    run = run_path(root)
    raw = (root / "bridge.json").read_bytes()
    report = observer("bridge", run, "--report", root / "bridge.json", "--checked")
    require(raw == projection.encode(report), "changed bridge report")
    if compiled is not None:
        repeated(compiled, raw, "different compiled observation")
    for name, sha in machine["normalized"].items():
        expect(name + " relocation", report["instructions"][name]["normalized_sha256"], sha)
    controls = observer("bridge", run, "--report", root / "bridge.json", "--labels")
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
            "fresh_match": compiled is not None, "sha256": projection.digest(raw)}


def lifetime_observation(root, drops=None):
    run = run_path(root / "bridge")
    raw = (root / "lifetime.json").read_bytes()
    report = observer("lifetime", run, "--report", root / "lifetime.json", "--checked")
    require(raw == projection.encode(report), "changed lifetime report")
    if drops is not None:
        repeated(drops, raw, "different release observation")
    controls = observer("lifetime", run, "--report", root / "lifetime.json", "--labels")
    expect("changed fields", len(controls["changed_fields"]), 14)
    expect("capacity masks", [p["drops"] for p in report["profiles"].values()], [256]*5)
    expect("batch cases", len(report["batches"]), 16)
    totals = report["all_drops"]
    expect("ownership checks", [totals[k] for k in ("drops", "releases", "zero_length_releases",
           "released_bytes", "live_bytes", "rejected_changes")],
           [1296, 5248, 2176, 16716200, 11625850, 26245])
    return {**{k: v for k, v in report.items() if k != "batches"}, "controls": controls,
            "fresh_match": drops is not None, "sha256": projection.digest(raw)}


def parent(stage, root):
    earlier = PLAN[stage]["parent"]
    return earlier, root / ("seeded" if earlier == "seed" else earlier)


def linked_image(stage, root):
    while stage != "boundary":
        stage, root = parent(stage, root)
    return root / "observed/project"


def extension(stage, previous, out, prior, image=None):
    modules, machine = generated(stage, image, previous)
    if stage in ("capture", "seed"):
        inherited = set(inventory(previous / "proof"))
        new = {n + "." + ext for n in modules for ext in ("lean", "olean", "log")}
        require(inherited.isdisjoint(new), "shadows a qualified module")
        require(set(inventory(out)) == inherited | new | {stage + "-report.json"},
                "driver proof inventory" if stage == "capture" else "generator proof inventory")
    record = proof_record(previous, out, modules, machine, stage=stage)
    compare(out / (stage + "-report.json"), record)
    controls = image_record(stage, image, controls=True) if stage in IMAGES else None
    request = dict(prior=prior, expected=ARCHIVES[stage]["combined"], modules=record["modules"],
                   machine=machine, controls=controls)
    current = json.loads(arm.run_checker("reconciliation/proof_series", ["coverage", stage],
                                           [arm.encoded(request)]))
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
        info = json.loads(arm.run_checker("reconciliation/stack_checks", ["archive-identity", folder], ()))
        expect(at + " evidence", info["fingerprint"], ARCHIVES[at]["fingerprint"])
        pending.append((at, folder, info["files"]))
        at, folder = parent(at, folder)
    command = ["bash", HERE / "stack_archive.sh", "--archive", folder]
    if independent:
        command.append("--independent")
    parent_result = subprocess.run(command, capture_output=True, env=dict(os.environ, PYTHON=sys.executable))
    require(not parent_result.returncode, parent_result.stderr.decode().strip() or "invalid stack archive")
    old = json.loads(parent_result.stdout)
    reports = {"refill": replay if stage == "refill" else generator_report,
               "push": replay, "bridge": compiled, "lifetime": drops}
    for at, folder, count in reversed(pending):
        _, previous = parent(at, folder)
        out = folder / "proof"
        image = linked_image(at, folder) if at in ("boundary", *IMAGES) else None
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
                expect("fresh observation files", sorted(inventory(observed)), ["allocation.json", "observation.json"])
                current["fresh"] = {
                    name: repeated(observed / (name + ".json"), (folder / "observed" / (name + ".json")).read_bytes(),
                                   "different fresh " + name) for name in ("allocation", "observation")}
            result.update(boundary=current, projection=old["projection"], study_cases=old["study"]["cases"],
                          object_sha256=old["study"]["object_sha256"])
        elif at in IMAGES:
            linked(at, folder, previous, current, machine, reports[at])
            result = {**old, **result, at: current}
            if at == "refill":
                del result["projection"]
        if at == stage and rebuilt is not None:
            if at == "lifetime":
                require(not rebuilt.resolve().is_relative_to(folder.resolve()),
                        "supply a trusted rebuild outside the archive")
            item = result if image is None else current
            item["identical_rebuild_files"] = compare_proofs(out, rebuilt)
        old = result
    return old


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", choices=ARCHIVES, default="lifetime")
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--independent", action="store_true", help="regenerate the retail suite and earlier seeds")
    for key in ("rebuilt", "observed", "generator", "replay", "compiled", "drops"):
        p.add_argument("--" + key, type=Path)
    p.add_argument("--controls", action="store_true", help="run observation controls for the selected stage")
    args = p.parse_args()
    if args.controls:
        controls = {
            "capture": capture_controls, "seed": seed_controls,
            "boundary": boundary_controls, "refill": refill_controls,
            "push": push_controls, "bridge": bridge_controls,
        }
        if args.stage not in controls:
            p.error("--controls requires --stage capture, seed, boundary, refill, push or bridge")
        print(json.dumps(controls[args.stage](args.archive), sort_keys=True))
        raise SystemExit(0)
    order = list(ARCHIVES)
    for option, first in (("replay", "refill"), ("generator", "push"), ("compiled", "bridge"), ("drops", "lifetime")):
        if getattr(args, option) is not None and order.index(args.stage) < order.index(first):
            p.error("--" + option + " requires stage " + first + " or later")
    if args.independent and args.stage not in ("capture", "seed"):
        p.error("--independent requires capture or seed")
    print(json.dumps(check(args.archive, args.rebuilt, args.observed, args.generator, args.replay,
                           args.compiled, args.drops, stage=args.stage, independent=args.independent),
                     indent=2, sort_keys=True, allow_nan=False))
