#!/usr/bin/env python3
"""Replay the bounded caller's two generator ranges using data from a relink.

--output compiles a pinned local interpreter. The Rust reference uses
ordinary division and tracks the physical bytes left in inactive fields.
Two poison patterns exercise scratch reuse. --report verifies an exact
offline result and never runs rustc or any archived program.
"""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import refill_image
else:
    import refill_image

require = refill_image.require
SOURCE = Path(__file__).with_suffix(".rs")
INTERPRETER = "aea58c625de1fc034457b656ed7d6a1573c4ac806358f1abf7dec475969688a3"
INPUT = "3a75f45f04fb114feade641f7daeceed84072340ea32319eb2bdd264a6eba5a2"
REPORT = "ef43201b512127f336b57f5087b202b3de2a4c65c85ef0bb0a79e4ddba18b474"
WIDTH = 65535
SEED = 0x0123456789ABCDEF
CASES = ((SEED, 1_000_000), (0, 1), (1, WIDTH-1), (1 << 63, WIDTH), (2**64-1, WIDTH+1))
COLUMNS = ("kind", "scheduled", "collected", "waived", "count", "assessed_count", "assessed_fee", "flags")
WIDTHS = (1, 8, 8, 8, 8, 8, 8, 1)
DECISIONS = ("payment", "maintenance", "waiver", "zero_fee")

# Flip a bit in a caller word, or a named table lane, after extraction.
# Check the predicted first mismatch or guard, even when the code digest
# by itself would have rejected the edit.
EDITS = (
    ("multiplier", 53, 5, "slot at row 0"),
    ("hash pointer", 57, 10, "store footprint at row 0"),
    ("inverse", 59, 5, "store footprint at row 5"),
    ("setup stack", 63, 10, "store overlap"),
    ("revision", 70, 5, "slot at row 0"),
    ("shift", 101, 10, "state at row 0"),
    ("dispatch", 108, 0, "store footprint at row 0"),
    ("count residue", 114, 10, "slot at row 0"),
    ("payment hash", 123, 5, "slot at row 0"),
    ("hash store", 124, 12, "store footprint at row 0"),
    ("payment tag", 126, 5, "slot at row 0"),
    ("flag overlap", 127, 10, "store overlap"),
    ("zero select", 133, 12, "slot at row 0"),
    ("payment skip", 142, 8, "escaped pc"),
    ("price base", 154, 10, "slot at row 6"),
    ("tariff index", 152, 10, "tariff index"),
    ("rotate", 161, 10, "state at row 48"),
    ("waiver select", 166, 0, "state at row 6"),
    ("net amount", 173, 10, "slot at row 48"),
    ("maintenance state", 158, 10, "state at row 6"),
    ("absent stale", 184, 10, "store footprint at row 6"),
    ("effective", "lane11", 0, "slot at row 6"),
    ("account", "lane0", 0, "slot at row 0"),
    ("tariff", "lane6", 0, "tariff at row 6"),
    ("revision table", "lane2", 0, "slot at row 0"),
)


def _encode(report):
    return (json.dumps(report, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("ascii")


def _inputs(machine):
    chunks = []
    for name, n, bits in (("setup", 29, 32), ("body", 84, 32), ("table", 12, 64)):
        values = machine.get(name)
        require(isinstance(values, (list, tuple)) and len(values) == n and
                all(type(x) is int and 0 <= x < 1 << bits for x in values), "invalid " + name)
        chunks.append(struct.pack("<" + ("I" if bits == 32 else "Q")*n, *values))
    binary = b"".join(chunks)
    source = SOURCE.read_bytes()
    require(sha256(binary).hexdigest() == INPUT, "changed generator input")
    require(sha256(source).hexdigest() == INTERPRETER, "changed local generator interpreter")
    return source, binary


def _read(stream, n):
    block = stream.read(n)
    require(len(block) == n, "short generator trace")
    return block


def _case(stream, seed, rows):
    receipts, states = [sha256(), sha256()], sha256()
    columns = {name: sha256() for name in COLUMNS}
    chunks = []
    for lo in range(0, rows, WIDTH):
        hi = min(rows, lo+WIDTH)
        span = hi-lo
        block = _read(stream, 8*span)
        states.update(block)
        final = struct.unpack_from("<Q", block, len(block)-8)[0]
        for digest in receipts:
            digest.update(_read(stream, 160*span))
        current = sha256()
        for name, width in zip(COLUMNS, WIDTHS, strict=True):
            block = _read(stream, width*span)
            columns[name].update(block)
            current.update(block)
        chunks.append([lo, hi, current.hexdigest()])
    visits = list(struct.unpack("<113Q", _read(stream, 113*8)))
    payment, maintenance, waiver, zero = struct.unpack("<4Q", _read(stream, 4*8))
    sums = list(struct.unpack("<7Q", _read(stream, 7*8)))
    require(payment + maintenance == rows and sums[0] == maintenance and sums[4] == payment
            and sums[1] == sums[2] + sums[3] and waiver <= maintenance and zero <= payment,
            "inconsistent balances")
    # Setup 53..81, kind test 101..108, payment 109..142, maintenance
    # 143..166, fourth draw 167..173, maintenance epilogue 174..184.
    expected = ([1]*29 + [rows]*8 + [payment]*34 + [maintenance]*24 +
                [waiver]*7 + [maintenance]*11)
    require(visits == expected, "unexpected instructions visited")
    require(receipts[0].digest() != receipts[1].digest(), "identical stale scratch")
    return {
        "seed": seed, "rows": rows, "visits": visits, "instructions": sum(visits),
        "decisions": dict(zip(DECISIONS, (payment, maintenance, waiver, zero), strict=True)),
        "sums": sums, "draws": 3*rows + waiver, "states_sha256": states.hexdigest(),
        "final_state": final, "receipts_sha256": [d.hexdigest() for d in receipts],
        "column_sha256": {k: h.hexdigest() for k, h in columns.items()},
        "live_bytes": sum(WIDTHS)*rows, "chunks": chunks,
    }


def _report(stream):
    first, *rest = [_case(stream, *case) for case in CASES]
    require(not stream.read(1), "trailing generator bytes")
    return {**first, "edge_cases": rest, "scratch_patterns": [0xa5, 0x5a],
            "execution_edits": {k: reason for k, _, _, reason in EDITS},
            "input_sha256": INPUT, "interpreter_sha256": INTERPRETER}


def _mutations(program, binary):
    baseline = subprocess.check_output([program, "--sample"], input=binary)
    require(len(baseline) == 64*(8+320+50) + 124*8, "unexpected sample length")
    for key, position, bit, reason in EDITS:
        if isinstance(position, str):
            offset = 113*4 + 8*int(position.removeprefix("lane"))
        else:
            offset = 4*(position-53 if position < 82 else position-101+29)
        changed = bytearray(binary)
        changed[offset + bit//8] ^= 1 << (bit % 8)
        out = subprocess.run([program, "--sample"], input=changed, capture_output=True)
        require(out.returncode != 0 and any(line.endswith(reason.encode()) for line in out.stderr.splitlines()),
                "wrong generator failure for " + key)


def run(machine):
    source, binary = _inputs(machine)
    with TemporaryDirectory(prefix="refill-interpreter-") as tmp:
        work = Path(tmp)
        (work / SOURCE.name).write_bytes(source)
        program = work / "interpret"
        subprocess.run(["rustc", "--edition=2021", "-D", "warnings", "-C", "opt-level=3",
                        "-C", "overflow-checks=yes", SOURCE.name, "-o", program], cwd=work, check=True)
        _mutations(program, binary)
        with (work / "trace").open("w+b") as stream:
            subprocess.run([program], input=binary, stdout=stream, check=True)
            stream.seek(0)
            report = _report(stream)
    return check(machine, report)


def check(machine, report):
    _inputs(machine)
    require(sha256(_encode(report)).hexdigest() == REPORT, "changed generator observations")
    return report


def controls(machine, report):
    check(machine, report)
    rejected = []
    for key, value in report.items():
        changed = deepcopy(report)
        if isinstance(value, dict):
            del changed[key][next(iter(value))]
        elif isinstance(value, list):
            changed[key].pop()
        elif isinstance(value, str):
            changed[key] = value[:-1]
        else:
            changed[key] += 1
        try:
            check(machine, changed)
        except ValueError as e:
            require(str(e) == "changed generator observations", "wrong report rejection")
            rejected.append(key)
        else:
            raise ValueError("accepted generator report change " + key)
    return sorted(rejected)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--image", type=Path, required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path, help="new result using trusted local rustc")
    mode.add_argument("--report", type=Path, help="existing report to compare offline")
    p.add_argument("--controls", action="store_true", help="reject changed report fields")
    args = p.parse_args()
    machine = refill_image.check(args.image)
    if args.output:
        if args.output.exists():
            p.error("choose a new output file")
        report = run(machine)
        with args.output.open("xb") as out:
            out.write(_encode(report))
    else:
        raw = args.report.read_bytes()
        report = check(machine, json.loads(raw))
        require(raw == _encode(report), "noncanonical generator report")
    print("Retail rows", report["rows"], "instructions per pattern", report["instructions"],
          "edge cases", len(report["edge_cases"]), "execution edits", len(report["execution_edits"]))
    if args.controls:
        print("Rejected", len(controls(machine, report)), "report changes")
