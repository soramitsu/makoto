#!/usr/bin/env python3
"""Check the physical ARM64 caller frame and register bank around record_batch.

Use a trusted local checkout. --output compiles a new harness using the
pinned source closure and executes it only after checking all three
instruction ranges. --report compares observations as data. The study
executable in delta-run is never executed. --controls exercises the
image reader and report comparison separately.

The top-level cases describe the original calls. The harness retries
each ledger refusal on the same vectors at the committed position and
also compares each successful call with the same range in two parts.
Both continuations use the actual returned ledger bytes.
"""
import argparse
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import boundary_probe, boundary_image
else:
    import boundary_probe
    import boundary_image

projection = boundary_probe.projection
encode, digest, require = projection.encode, projection.digest, projection.require
CHECKER = "reconciliation/bridge_calls"
PROBE = "d51f0efcedf8f2c6000bee1e0c4bc0235fee1a9ca755e86aab5d19a0db70f6fd"
# Clear only the signed BL displacement after resolving its exact target.
# The adapter is common to the timed source and bounded relink.
PINS = {
    "observer": (57, 30, "5be26dec07ca3c6e77517bbf1161e75f6ea21c999b297a5c15c87db92dd3392c"),
    "adapter": (77, 71, "b95dd0779a65cafde124e8236b36805e091702b159bbcdc350ccd6c132101c0d"),
    "kernel": (354, None, "61b09af387cde41e7e63abfae5aa5bdc12e86409abc4313c2f09a13fead815c2"),
}


def _checked(name, start, words, target):
    count, index, pin = PINS[name]
    require(len(words) == count and start % 4 == 0, "wrong span " + name)
    normalized = words.copy()
    if index is not None:
        displacement = target - (start + 4*index)
        require(displacement % 4 == 0 and -(1 << 27) <= displacement < (1 << 27) and
                words[index] == (0x94000000 | ((displacement // 4) & 0x3ffffff)),
                "wrong call " + name)
        normalized[index] = 0x94000000
    data = struct.pack(f"<{count}I", *normalized)
    require(digest(data) == pin, "wrong instructions " + name)
    return data


def _read(path, observer):
    require(path.is_file() and not path.is_symlink(), "missing or indirect bridge image")
    image = boundary_image.arm.Image(path)
    code = boundary_image.code._code
    adapter, a = code(image, "ffi12record_batch")
    kernel, k = code(image, boundary_image.arm.SYMBOL)
    result = {"adapter": (adapter, a, kernel), "kernel": (kernel, k, None)}
    if observer:
        entry, w = code(image, "_makoto_bridge")
        result["observer"] = (entry, w, adapter)
    return result


def _body(image):
    return {name: _checked(name, *args) for name, args in image.items()}


def _prepare(run):
    files = projection.sources(run)
    probe = Path(__file__).with_suffix(".rs").read_bytes()
    require(digest(probe) == PROBE, "changed bridge probe")
    files["projection_run.rs"] = probe
    study = _body(_read(run / "measure", False))
    bundle = json.loads(boundary_image.arm.run_checker(CHECKER, ["prepare"], []))
    report = {
        **bundle["report"],
        "host": projection.oracle.HOST, "rustc": projection.oracle.RUSTC,
        "probe_sha256": PROBE, "object_sha256": projection.oracle.OBJECT,
        "adapter_source_sha256": digest(files["selfcheck.rs"]),
        "reference_sha256": digest(files["checked.rs"]),
        "instructions": {k: {"words": n, "relocated_bl_index": i, "normalized_sha256": h}
                         for k, (n, i, h) in PINS.items()},
        "frame_bytes_per_call": 768, "ledger_offset": 128, "columns_offset": 224,
        "header_bytes_per_call": 192, "registers": [*range(19, 31), 31],
        "trace_word_controls": 115, "payload_byte_controls": 675,
    }
    return report, files, study, bundle["stdin"].encode("ascii"), bundle["stdout"].encode("ascii")


def expected(run):
    """Reconstruct the complete expected observation without executing it."""
    return _prepare(run)[0]


def _execute(program, study, stdin, stdout):
    machine = _read(program, True)
    bodies = _body(machine)
    require(all(bodies[k] == value for k, value in study.items()), "changed compiled bridge")
    actual = subprocess.check_output([program], input=stdin)
    require(actual == stdout, "different bridge results")
    return machine


def check(run):
    report, files, study, stdin, stdout = _prepare(run)
    with TemporaryDirectory(prefix="bridge-probe-") as tmp:
        program = projection.compile_in(Path(tmp), files)
        _execute(program, study, stdin, stdout)
    return report


def _compare(report, raw):
    require(raw == encode(report), "changed bridge report")


def controls(run, report):
    # The retained adapter and kernel are read as data.
    # No altered code is linked or executed.
    original = expected(run)
    _compare(original, encode(report))
    image = _read(run / "measure", False)
    _body(image)
    rejected = {}
    for name, (base, words, target) in image.items():
        count = 0
        for i in range(len(words)):
            for bit in range(32):
                alt = words.copy()
                alt[i] ^= 1 << bit
                try:
                    _checked(name, base, alt, target)
                except ValueError as err:
                    why = "wrong call " if i == PINS[name][1] else "wrong instructions "
                    require(str(err) == why+name, "different bridge code rejection")
                    count += 1
                else:
                    raise ValueError("accepted changed bridge code")
        rejected[name] = count
    edits = json.loads(boundary_image.arm.run_checker(
        CHECKER, ["controls"], [encode(original), encode(report)]))
    return {"single_bit_edits": rejected, "changed_fields": edits}


def transcript(run, raw):
    """Recover each output from retained case records before the fingerprint check."""
    checked = json.loads(boundary_image.arm.run_checker(CHECKER, ["audit"], [raw]))
    _compare(expected(run), raw)
    return checked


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
        rejected = controls(args.run, record)
        print("Code changes", rejected["single_bit_edits"], "report changes", len(rejected["changed_fields"]))
    if args.output:
        with args.output.open("xb") as dest:
            dest.write(encode(record))
    print("Original cases", len(record["cases"]), "outcomes by code", record["outcomes_by_code"])
    print("Refusal retries", record["retries"]["calls"], "successful splits", record["splits"]["cases"])
    total = record["all_calls"]
    print("Calls", total["calls"], "continuation changes", total["continuation_edits"])
    print("Reserved bytes", total["reserved_bytes"], "including tail bytes", total["tail_bytes"])
