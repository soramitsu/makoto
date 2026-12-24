#!/usr/bin/env python3
"""Check four retail recordings as data and compare their branch bytes directly."""
import argparse
import json
from pathlib import Path
import re

if __package__:
    from . import regenerated_run as run
else:
    import regenerated_run as run

check, digest = run.check, run.digest
FLAGS = bytes(i & ~7 for i in range(256))
WRAPPED_RTS = {
    "snapshot": "994c5db781336f86786ded76c9fe728b4d52b7bfd9577e1f39c6704584fceaba",
    "regenerated": "4bf1d8f96b60c5fc4503a3f7bb8708d7f1df87495d74726cbeb132510d5d37f4",
}
# The model-specific adapter declarations extracted from the two releases
# are byte-identical, including the branch-kind enumeration and its order.
ABI = {
    "arm_snapshot.h": "73b15020d99bb38adebabc22c286dc2da873772a36c0774d7322bc3f9aeb6679",
    "kind.h": "0b8e648f32dc61769c44562696289a116b240f2bc3bdf192cb5592e3ae7723f9",
}


def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False)+"\n").encode()


def saved(path, expected):
    data = run.read(path, 1 << 20, "missing result "+path.name)
    check(data == canonical(expected), "changed result "+path.name)
    return digest(data)


def provenance(folder, report):
    """Check the consistency of the build record. No object is run or trusted."""
    data = run.read(folder/"build.json", 1 << 20, "missing build record")
    build = json.loads(data)
    check(data == canonical(build) and set(build) == {"inputs", "object_sha256", "executable_sha256"},
          "wrong build record")
    inputs = build["inputs"]
    observer = run.observer_inputs(report["uninterrupted"])
    expected = {"armv9.c", *ABI, *observer, *report["runtime_sources"]}
    check(set(inputs) == expected, "different compiled files")
    for value in [build["object_sha256"], build["executable_sha256"], *inputs.values()]:
        check(isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value), "bad build digest")
    check(inputs["armv9.c"] == report["model_sha256"], "different model")
    for name, pin in ABI.items():
        check(inputs[name] == pin, "different ABI "+name)
    runtime = report["runtime_sources"] | {"rts.c": WRAPPED_RTS[report["profile"]]}
    for name, pin in runtime.items():
        check(inputs[name] == pin, "different runtime "+name)
    for name, content in observer.items():
        check(inputs[name] == digest(content), "different observer "+name)
    return build, digest(data)


def recordings(root, report):
    """Fetch bytes only after validating the records against the original schedule."""
    continuous = report["uninterrupted"]
    for observation in report["observations"]:
        if continuous:
            sub = root
        else:
            index, = observation["segments"]
            sub = root/str(index)
        yield run.pinned(sub/"branches.bin", observation["steps"]+1, observation["branch_sha256"])


def aligned(parts, live, recent):
    """Compare every step, omitting repeated process openings at the cuts."""
    first = 8 | (run.RESET if recent else run.CALL)
    check(parts and all(p[:1] == bytes([first]) for p in parts), "wrong process opening")
    if recent:
        normalized, corrections = run.stitch(parts)
    else:
        normalized = parts[0]+b"".join(p[1:] for p in parts[1:])
        corrections = [0]*len(parts)
    check(normalized == live, "continuous and segmented branch samples disagree")
    tags = live.translate(bytes(x & 7 for x in range(256)))
    counts = {name: tags.count(i) for i, name in enumerate(run.KINDS)}
    check(sum(counts.values()) == len(tags), "unrecognized branch kind")
    return dict(continuous_sha256=digest(live), continuous_samples=len(live),
                segmented_sha256=digest(b"".join(parts)), segmented_samples=sum(map(len, parts)),
                repeated_openings=len(parts)-1, changed_fallthroughs=corrections,
                first=live[0], last=live[-1], continuous_kind_samples=counts)


def difference(old, new):
    check(old.translate(FLAGS) == new.translate(FLAGS), "different branch flags")
    return sum(x != y for x, y in zip(old, new, strict=True))


def compare(evidence, folder):
    machine = evidence/"niuepay-machine"
    original = machine/"continuous"
    trial = run.split.propose(evidence)
    prior = run.reference(trial, original)
    summary = {}
    previous = None
    visible = None
    for recent in (False, True):
        profile = "regenerated" if recent else "snapshot"
        records = {}
        streams = {}
        same_build = None
        for mode in ("segments", "continuous"):
            name = mode if recent else "snapshot-"+mode
            sub = folder/name
            print("Checking", name, flush=True)
            row = run.versions(recent) | run.verify(
                trial, prior, original, machine/"retail-steps", sub/"run", mode, recent)
            report = saved(sub/"report.json", row)
            build, identity = provenance(sub, row)
            inputs = build["inputs"]
            # The adapter changes to handle individual commands or a single boot.
            common = (build["object_sha256"], {k: v for k, v in inputs.items()
                if k not in ("vector_sail.c", "vector_continuous.h")})
            if same_build is None:
                same_build = common
            check(common == same_build, "different model object or shared observer inputs")
            check(row["full_schedule"] and row["steps"] == run.whole.STEPS and
                  row["packet_bytes"] == run.PACKET_BYTES, "incomplete run")
            record = (row["matched_packets"], row["result"], row["final_pc"],
                      [{k: v for k, v in x.items() if k != "request"} for x in row["visible"]])
            if visible is None:
                visible = record
            check(record == visible, "different visible execution")
            records[mode] = dict(build_sha256=identity, report_sha256=report,
                                 executable_sha256=build["executable_sha256"])
            streams[mode] = list(recordings(sub/"run", row))
            if recent and mode == "segments":
                derived = row["derived_splice"]
        parts = streams["segments"]
        live, = streams["continuous"]
        alignment = aligned(parts, live, recent)
        check(alignment["continuous_sha256"] == row["observations"][0]["branch_sha256"],
              "changed continuous stream")
        if recent:
            check(alignment["continuous_sha256"] == derived["branch_sha256"] and
                  alignment["changed_fallthroughs"] == derived["changed_fallthroughs"],
                  "different derived splice")
            old_parts, old_live = previous
            deltas = [difference(x, y) for x, y in zip(old_parts, parts, strict=True)]
            full_delta = difference(old_live, live)
            check(full_delta == row["observations"][0]["differences_from_snapshot"],
                  "unexpected number of differing branch kinds")
        previous = parts, live
        summary[profile] = dict(model_sha256=row["model_sha256"], object_sha256=build["object_sha256"],
                                recordings=records, **alignment)
    return dict(steps=run.whole.STEPS, result=row["result"], final_pc=row["final_pc"],
                packet_bytes=run.PACKET_BYTES, instruction_sha256=run.PACKETS,
                pc_schedule_sha256=trial.plan["sha256"], reference_sha256=run.CHECKED,
                observations=row["observation_sources"], abi=ABI, proof_sha256=run.SEGMENTS,
                taken_transfers=row["observations"][0]["taken"],
                differing_kinds_continuous=full_delta, differing_kinds_segmented=sum(deltas),
                differing_kinds_by_segment=deltas,
                differing_flag_bits=0, **summary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    dest = parser.add_mutually_exclusive_group(required=True)
    dest.add_argument("--out", type=Path)
    dest.add_argument("--check", type=Path)
    args = parser.parse_args()
    if args.out and args.out.exists():
        parser.error("choose a new output file")
    report = compare(args.evidence, args.archive)
    if args.check:
        saved(args.check, report)
    else:
        run.whole.write(args.out, report)
    print(f"Four recordings matched over {report['steps']:,} instructions.")
    print(f"Different branch kinds at {report['differing_kinds_continuous']:,} continuous cuts.")
    print("No differing taken or validity bits. Both segmented reconstructions matched.")


if __name__ == "__main__":
    main()
