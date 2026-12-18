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
from collections import Counter
from copy import deepcopy
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import boundary_alloc, boundary_image
else:
    import boundary_alloc
    import boundary_image

projection = boundary_alloc.projection
encode, digest, require = projection.encode, projection.digest, projection.require
WIDTHS = projection.oracle.WIDTHS
LIMIT = 65_535
MAX = (1 << 64) - 1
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


def _cases():
    # n, lo, hi, extra capacity, fault, fault position, overflow field.
    # Case zero exercises the observer controls on all 675 payload bytes.
    yield 3, 0, 3, 7, 0, None, None
    for n in (0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 255, 256, 65534, LIMIT):
        for extra in (0, 9):
            yield n, 0, n, extra, 0, None, None
    for n, lo, hi in ((7, 1, 6), (7, 3, 3), (7, 7, 7), (LIMIT, LIMIT, LIMIT),
                      (65536, 1, 65536), (65536, LIMIT, 65536)):
        yield n, lo, hi, 0, 0, None, None
    # Slice bounds and a shortened header at each position, including kind.
    for n, lo, hi in ((3, 2, 1), (3, 0, 4), (3, 4, 4), (3, MAX, MAX), (65536, 0, 65536)):
        yield n, lo, hi, 3, 7, None, None
    for lane in range(8):
        yield 7, 0, 6, 5, 8+lane, None, None
    # Both row kinds at the first, interior and final selected positions.
    for lo, hi in ((0, 17), (1, 18), (0, LIMIT)):
        for i in (lo, lo+1, lo+6, lo+7, hi-2, hi-1):
            for fault in (1, 2+i%2, 6):
                yield hi, lo, hi, 3, fault, i, None
            for field in ((0, 1, 2, 3) if i % 2 == 0 else (4, 5, 6)):
                yield hi, lo, hi, 3, 4 if field in (0, 4) else 5, i, field


def _delta(lo, stop):
    # Alternating maintenance (5 = 2 + 3) and payment (11 units at 7).
    payments = stop//2 - lo//2
    maintenance = stop - lo - payments
    return [maintenance, 5*maintenance, 2*maintenance, 3*maintenance,
            payments, 11*payments, 7*payments]


def _ledger(sums):
    words = []
    for i, value in enumerate(sums):
        if i not in (0, 4):
            words.append(value >> 64)
        words.append(value & MAX)
    return words


def _case(index, n, lo, hi, extra, fault, at, field):
    tag = ((index + 1)*0xd1b54a32d192ed03) & MAX
    capacities = [n + extra + (i if extra else 0) for i in range(8)]
    reserved = sum(x*w for x, w in zip(capacities, WIDTHS, strict=True))
    live = 50*n - (WIDTHS[fault-8] if fault >= 8 else 0)
    code = min(7, fault)
    stop = lo if code == 7 else hi if code == 0 else at
    change = _delta(lo, stop)
    # Force carries in the low limbs even on ordinary successful calls.
    opening = [1, MAX, 2*MAX, 3*MAX, 4, 5*MAX, 6*MAX]
    if field is not None:
        upper = MAX if field in (0, 4) else (1 << 128) - 1
        opening[field] = upper - change[field]
    sums = [a+b for a, b in zip(opening, change, strict=True)]
    request = [n, lo, hi, extra, fault, at or 0, tag, *opening]
    answer = [index, stop-lo, code, reserved, *_ledger(sums)]
    data = {"len": n, "lo": lo, "hi": hi, "extra": extra, "fault": fault,
            "position": at, "overflow_field": field, "accepted": stop-lo, "code": code,
            "reserved_bytes": reserved, "tail_bytes": reserved-live, "sums": sums}
    return data, request, answer


def _lines(rows):
    return "".join(" ".join(map(str, line))+"\n" for line in rows).encode("ascii")


def _summary(rows, cases, edits):
    counts = Counter(row["code"] for row in rows)
    return {
        "cases": cases, "calls": len(rows), "outcomes_by_code": [counts[i] for i in range(8)],
        "accepted": sum(row["accepted"] for row in rows),
        "reserved_bytes": sum(row["reserved_bytes"] for row in rows),
        "tail_bytes": sum(row["tail_bytes"] for row in rows),
        "continuation_edits": edits,
    }


def _continuations(records, inputs, outputs):
    # Predict each observed range, result and all twelve ledger words. The
    # native probe chooses its retry position from the real returned count.
    lines, retries, splits = [], [], []
    for i, (row, request, answer) in enumerate(zip(records, inputs, outputs, strict=True)):
        lo, hi, code = row["lo"], row["hi"], row["code"]
        lines.append([i, 0, lo, hi, *answer[1:]])
        if i == 0:
            lines.append(["controls", 115, 675])
        if code == 7:
            continue
        if code:
            start = lo + row["accepted"]
            require(start == row["position"] and start < hi, "wrong retry position")
            lines.append([i, 3, start, hi, 0, *answer[2:]])
            retries.append({**row, "accepted": 0})
        else:
            mid = lo + (hi-lo)//2
            prefix = [a+b for a, b in zip(request[-7:], _delta(lo, mid), strict=True)]
            lines.append([i, 1, lo, mid, mid-lo, 0, row["reserved_bytes"], *_ledger(prefix)])
            lines.append([i, 2, mid, hi, hi-mid, *answer[2:]])
            splits.extend([{**row, "accepted": mid-lo}, {**row, "accepted": hi-mid}])
        # SP, count, status and twelve ledger words changed one at a time.
        lines.append(["continuation", i, 15])
    n, k = len(retries), len(splits)//2
    return _lines(lines), {
        "retries": _summary(retries, n, 15*n),
        "splits": _summary(splits, k, 15*k),
        "all_calls": _summary([*records, *retries, *splits], len(records), 15*(n+k)),
    }


def _prepare(run):
    files = projection.sources(run)
    probe = Path(__file__).with_suffix(".rs").read_bytes()
    require(digest(probe) == PROBE, "changed bridge probe")
    files["projection_run.rs"] = probe
    study = _body(_read(run / "measure", False))
    records, inputs, outputs = zip(*(_case(i, *case) for i, case in enumerate(_cases())))
    stdout, continuations = _continuations(records, inputs, outputs)
    stdin = _lines(inputs)
    counts = Counter(row["code"] for row in records)
    report = {
        **continuations,
        "host": projection.oracle.HOST, "rustc": projection.oracle.RUSTC,
        "probe_sha256": PROBE, "object_sha256": projection.oracle.OBJECT,
        "adapter_source_sha256": digest(files["selfcheck.rs"]),
        "reference_sha256": digest(files["checked.rs"]),
        "instructions": {k: {"words": n, "relocated_bl_index": i, "normalized_sha256": h}
                         for k, (n, i, h) in PINS.items()},
        "frame_bytes_per_call": 768, "ledger_offset": 128, "columns_offset": 224,
        "header_bytes_per_call": 192, "registers": [*range(19, 31), 31],
        "trace_word_controls": 115, "payload_byte_controls": 675,
        "reserved_bytes": sum(row["reserved_bytes"] for row in records),
        "tail_bytes": sum(row["tail_bytes"] for row in records),
        "outcomes_by_code": [counts[i] for i in range(8)], "cases": list(records),
        "stdin_sha256": digest(stdin), "stdout_sha256": digest(stdout),
    }
    return report, files, study, stdin, stdout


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
    _compare(expected(run), encode(report))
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
    edits = []
    for key in report:
        altered = deepcopy(report)
        del altered[key]
        try:
            _compare(report, encode(altered))
        except ValueError as err:
            require(str(err) == "changed bridge report", "different report rejection")
            edits.append(key)
        else:
            raise ValueError("accepted changed bridge observation")
    return {"single_bit_edits": rejected, "changed_fields": sorted(edits)}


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
