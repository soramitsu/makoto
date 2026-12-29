#!/usr/bin/env python3
"""Interpret the measured ARM64 receipt generator as data.

--output builds the pinned local Rust interpreter. The Makoto reference
checks every output slot and post-draw state. --report checks a retained
record offline. Add --independent to recompute its expected stream.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import arm
else:
    import arm

START = 0x1000037A0
EXIT = 0x1000039B4
DATA = 0x10004A6D0
INPUT = 0x200000
CHECKER = "reconciliation/seed_words"
WORDS = (EXIT - START) // 4
IMAGE = "cea9b2c584fb741a0e71c08842b9c76380147afa6ac92c78cbd01bd8e2e50561"
PROBE = Path(__file__).with_suffix(".rs")


def _encode(report):
    return (json.dumps(report, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("ascii")


def _inputs(run):
    path = run / "measure"
    arm.require(path.is_file() and not path.is_symlink(), "missing measured executable")
    image = arm.Image(path)
    arm.require(sha256(image.data).hexdigest() == IMAGE, "wrong generator image")
    blocks = []
    for start, length in ((START, WORDS * 4), (DATA, 48)):
        arm.require(not any(start - 8 < p < start + length for p in image.patches), "generator fixup")
        blocks.append(image.read(start, length))
    source = PROBE.read_bytes()
    return source, arm.run_checker(CHECKER, ["inputs"], [b"".join(blocks), source])


def _execution_controls(program, binary, good):
    edits = json.loads(arm.run_checker(CHECKER, ["edits"], [binary]))
    arm.require(len(edits) == 17, "incomplete generator edits")
    for label, expected, changed in edits:
        run = subprocess.run([program, "--sample"], input=bytes(changed), capture_output=True)
        if isinstance(expected, str):
            arm.require(run.returncode != 0 and expected.encode() in run.stderr,
                        "wrong guard for " + label)
        else:
            arm.require(run.returncode == 0 and len(run.stdout) == len(good),
                        "unexpected fault for " + label)
            first = json.loads(arm.run_checker(CHECKER, ["difference"], [run.stdout, good]))
            arm.require(first == expected, "wrong first mismatch for " + label)


def build(run):
    """Compile only the pinned local interpreter. Its inputs are 580 bytes of data."""
    source, binary = _inputs(run)
    with TemporaryDirectory(prefix="seed-probe-") as tmp:
        work = Path(tmp)
        (work / PROBE.name).write_bytes(source)
        program = work / "interpret"
        subprocess.run(["rustc", "--edition=2021", "-D", "warnings", "-C", "opt-level=3",
                        "-C", "overflow-checks=yes", PROBE.name, "-o", program], cwd=work, check=True)
        observations = work / "observations"
        with observations.open("wb") as stream:
            subprocess.run([program], input=binary, stdout=stream, check=True)
        report = json.loads(arm.run_checker(CHECKER, ["trace"], [], trailing=[observations]))
        with observations.open("rb") as stream:
            _execution_controls(program, binary, stream.read(64*168))
    return check(run, report)


def check(run, report, independent=False):
    _inputs(run)
    raw = _encode(report)
    arm.run_checker(CHECKER, ["check"], [raw])
    if independent:
        arm.require(raw == arm.run_checker(CHECKER, ["report"], []), "generator regeneration")
    return report


def controls(run, report):
    """Exercise the offline record reader without running the interpreter."""
    _inputs(run)
    return json.loads(arm.run_checker(CHECKER, ["controls"], [_encode(report)]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, required=True, help="measured delta-run directory")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path, help="new report from the local Rust interpreter")
    mode.add_argument("--report", type=Path, help="retained results to validate as data")
    parser.add_argument("--independent", action="store_true", help="also regenerate retained results")
    parser.add_argument("--controls", action="store_true", help="reject altered reports")
    args = parser.parse_args()
    if args.output:
        if args.output.exists():
            parser.error("choose a fresh output file")
        data = build(args.run)
        with args.output.open("xb") as dest:
            dest.write(_encode(data))
    else:
        raw = args.report.read_bytes()
        data = check(args.run, json.loads(raw), args.independent)
        arm.require(raw == _encode(data), "noncanonical report")
    print("Checked", data["rows"], "receipts and states,", data["instructions"], "instructions,",
          len(data["execution_edits"]), "instruction and table edits")
    if args.controls:
        print("Rejected", len(controls(args.run, data)), "report changes")
