#!/usr/bin/env python3
"""Observe ordinary Rust destruction for every allocation mask of Columns.

Use a trusted checkout. --output rebuilds with a GlobalAlloc observer,
checks the fresh executable and runs it. The observer changes drop glue.
Its instruction pin applies only to this harness. --report checks data
against independent predictions and executes no retained image.
"""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import bridge_probe
else:
    import bridge_probe

projection, image = bridge_probe.projection, bridge_probe.boundary_image
encode, digest, require = projection.encode, projection.digest, projection.require
WIDTHS = projection.oracle.WIDTHS
PROBE = "326e0253bc7c9b54c27acbb69f10d981a5278c0889c5ac3cfe7a9cf190739c65"
DROP = "1bbc93345f906ee5d0e0017d6daf1ff9dde2d07423db5805d28b150e0bd22d7c"
MODES = ("empty", "full", "mixed", "cleared", "refilled")


def _columns(mode, mask):
    """Each event carries lane, capacity, length, bytes and alignment."""
    for i, width in enumerate(WIDTHS):
        if mask & (1 << i):
            cap = 7 if mode < 2 else 9 + i
            length = (0, cap, i, 0, i + 1)[mode]
            yield i, cap, length, cap * width, width


def _batches():
    # An unreachable defect at len denotes success. Check positions on
    # both sides of the boundary and in the short final batch.
    for n, width, stops in (
        (1, 1, (0,)),
        (3, 7, (1,)),
        (23, 7, (0, 6, 7, 8, 21, 22)),
        (1_000_000, 65_535, (65_534, 65_535, 65_536, 999_999)),
    ):
        for defect in (*stops, n):
            yield n, width, defect


def _batch(n, width, defect):
    code = int(defect < n)
    calls = (defect + code + width - 1) // width
    reads = min(n, calls * width)
    last = reads - (calls - 1) * width
    cap = min(n, width)
    fields = [(i, cap, last, cap * w, w) for i, w in enumerate(WIDTHS)]
    # Even positions are maintenance and odd positions are payments.
    payments = defect // 2
    maintenance = defect - payments
    sums = [maintenance, 5*maintenance, 2*maintenance, 3*maintenance,
            payments, 11*payments, 7*payments]
    record = {"rows": n, "width": width, "defect": defect if code else None,
              "calls": calls, "reads": reads, "accepted": defect, "code": code,
              "capacity": cap, "final_length": last, "sums": sums}
    return record, fields, [calls, reads, defect, code, *sums]


def _line(values):
    return (" ".join(map(str, values)) + "\n").encode("ascii")


def _output(index, fields, extra=()):
    n = len(fields)
    # Per event, change pointer, size, alignment and remove the event.
    # Also swap each adjacent pair and append one unexpected event.
    edits = 4*n + max(0, n-1) + 1
    return _line([index, edits, n, *(x for field in fields for x in field), *extra])


def _summary(groups):
    counts = [len(fields) for fields in groups]
    events = [event for fields in groups for event in fields]
    n = len(events)
    changes = {"pointer": n, "size": n, "alignment": n, "omission": n,
               "swap": sum(max(k-1, 0) for k in counts), "extra": len(groups)}
    return {
        "drops": len(groups), "releases": n,
        "released_bytes": sum(e[3] for e in events),
        "live_bytes": sum(e[2]*e[4] for e in events),
        "releases_by_lane": [sum(e[0] == lane for e in events) for lane in range(8)],
        "zero_length_releases": sum(e[2] == 0 for e in events),
        "observer_changes": changes, "rejected_changes": sum(changes.values()),
    }


def _prepare(run):
    files = projection.sources(run)
    probe = Path(__file__).with_suffix(".rs").read_bytes()
    require(digest(probe) == PROBE, "changed lifetime probe")
    files["projection_run.rs"] = probe
    groups, inputs, lines, profiles = [], [], [], {}
    for mode, name in enumerate(MODES):
        start = len(groups)
        for mask in range(256):
            fields = list(_columns(mode, mask))
            inputs.append(_line([mode, mask]))
            lines.append(_output(len(groups), fields))
            groups.append(fields)
        profiles[name] = {**_summary(groups[start:]), "stdout_sha256": digest(b"".join(lines[start:]))}
    batches = []
    for args in _batches():
        record, fields, output = _batch(*args)
        inputs.append(_line([5, *args]))
        lines.append(_output(len(groups), fields, output))
        groups.append(fields)
        batches.append(record)
    stdin, stdout = b"".join(inputs), b"".join(lines)
    report = {
        "probe_sha256": PROBE, "source_sha256": {k: digest(v) for k, v in files.items()},
        "object_sha256": projection.oracle.OBJECT, "rustc": projection.oracle.RUSTC,
        "host": projection.oracle.HOST, "instrumented_drop_sha256": DROP,
        "instrumented_drop_words": 226, "kernel_sha256": bridge_probe.PINS["kernel"][2],
        "column_bytes": list(WIDTHS), "profiles": profiles, "batches": batches,
        "all_drops": _summary(groups), "stdin_sha256": digest(stdin), "stdout_sha256": digest(stdout),
    }
    return report, files, stdin, stdout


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
    _compare(expected(run), encode(report))
    rejected = []
    for key in sorted(report):
        changed = report.copy()
        del changed[key]
        try:
            _compare(report, encode(changed))
        except ValueError as err:
            require(str(err) == "changed lifetime report", "different lifetime rejection")
            rejected.append(key)
        else:
            raise ValueError("accepted changed lifetime evidence")
    return {"changed_fields": rejected}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run", type=Path, required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--report", type=Path)
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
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
