#!/usr/bin/env python3
"""Observe ordinary Rust destruction for every allocation mask of Columns.

Use a trusted checkout. --output rebuilds with a GlobalAlloc observer,
checks the fresh executable and runs it. The observer changes drop glue.
Its instruction pin applies only to this harness. --report checks data
against independent predictions and executes no retained image. Use
--archive for the independent transcript and batch mutation checks.
"""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import bridge_probe
else:
    import bridge_probe

projection, image = bridge_probe.projection, bridge_probe.boundary_image
encode, digest, require = projection.encode, projection.digest, projection.require
PROBE = "326e0253bc7c9b54c27acbb69f10d981a5278c0889c5ac3cfe7a9cf190739c65"
DROP = "1bbc93345f906ee5d0e0017d6daf1ff9dde2d07423db5805d28b150e0bd22d7c"
RUN = "bridge/push/refill/boundary/projection/seeded/capture/stack/caller/arm/validation/delta-run"
CHECKER = "reconciliation/lifetime_events"


def _prepare(run):
    files = projection.sources(run)
    probe = Path(__file__).with_suffix(".rs").read_bytes()
    require(digest(probe) == PROBE, "changed lifetime probe")
    files["projection_run.rs"] = probe
    bundle = json.loads(image.arm.run_checker(CHECKER, ["prepare"], []))
    report = {
        "probe_sha256": PROBE, "source_sha256": {k: digest(v) for k, v in files.items()},
        "object_sha256": projection.oracle.OBJECT, "rustc": projection.oracle.RUSTC,
        "host": projection.oracle.HOST, "instrumented_drop_sha256": DROP,
        "instrumented_drop_words": 226, "kernel_sha256": bridge_probe.PINS["kernel"][2],
        **bundle["report"],
    }
    return report, files, bundle["stdin"].encode("ascii"), bundle["stdout"].encode("ascii")


def audit(root):
    """Replay the retained transcript digests without running an archived executable."""
    raw = (root / "lifetime.json").read_bytes()
    predicted, _, stdin, stdout = _prepare(root / RUN)
    counts = json.loads(image.arm.run_checker(CHECKER, ["audit"], [raw, stdin, stdout]))
    _compare(predicted, raw)
    return counts


def expected(run):
    """Regenerate every event, including the exact release order, offline."""
    return _prepare(run)[0]


def _compiled(program):
    machine = image.arm.Image(program)
    _, words = image.code._code(machine, "6corpus3ffi7ColumnsEBG_")
    require(len(words) == 226 and digest(image._packed(words)) == DROP, "changed instrumented drop")
    entry, kernel = image.code._code(machine, image.arm.SYMBOL)
    bridge_probe._checked("kernel", entry, kernel, None)


def check(run):
    report, files, stdin, stdout = _prepare(run)
    with TemporaryDirectory(prefix="lifetime-probe-") as tmp:
        program = projection.compile_in(Path(tmp), files)
        _compiled(program)
        actual = subprocess.check_output([program], input=stdin)
    require(actual == stdout, "different release order, layout, live lengths or batch ledger")
    return report


def _compare(report, raw):
    require(raw == encode(report), "changed lifetime report")


def controls(run, report):
    return json.loads(image.arm.run_checker(CHECKER, ["controls"], [encode(expected(run)), encode(report)]))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--report", type=Path)
    mode.add_argument("--archive", type=Path, help="independently audit all event and batch records")
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    if args.archive:
        if args.run or args.controls:
            p.error("--archive runs the independent audit without --run or --controls")
        print(json.dumps(audit(args.archive), sort_keys=True))
        raise SystemExit(0)
    if not args.run:
        p.error("--run is required with --output or --report")
    if args.output:
        if args.output.exists():
            p.error("use a fresh output file")
        record = check(args.run)
    else:
        record = expected(args.run)
        _compare(record, args.report.read_bytes())
    if args.controls:
        print("Report changes", len(controls(args.run, record)["changed_fields"]))
    if args.output:
        with args.output.open("xb") as dest:
            dest.write(encode(record))
    print("Subset profiles", len(record["profiles"]), "batch cases", len(record["batches"]))
    print(record["all_drops"])
