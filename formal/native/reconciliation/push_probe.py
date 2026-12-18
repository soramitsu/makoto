#!/usr/bin/env python3
"""Replay push_row on both physical receipt streams from the generator.

Only locally pinned Rust interpreters execute. --output builds them and
--report checks an offline observation. --refill cross-checks a retained
generator report. The image supplies bytes, never host instructions.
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
    from . import boundary_storage, refill_probe
else:
    import boundary_storage
    import refill_probe

require, _encode = refill_probe.require, refill_probe._encode
SOURCE = Path(__file__).with_suffix(".rs")
INTERPRETER = "88dac781e72b3a2fdafbf0574471435adfe1666f6e47683d17251a8dedeb99c1"
INPUT = "fa5563c8856877fa0a17eb9dcb5336cff50a92a49a44c4955b8a2419d1c8204f"
REPORT = "287e5aa027d710ffacdb3569a3ba3348ff8e436ec15486fc76efd0b338e9b849"
ENTRY = 0x10000701C
WORDS = 143
GROW = (97, 100, 103, 106, 109, 112, 115, 140)
GUARD = (11, 20, 29, 38, 47, 59, 70, 130)

# Each change is made after the image checks. Require its specific
# interpreter failure, including paths absent from the retail input.
EDITS = (
    ("stack allocation", 0, 15, "save range"),
    ("callee save", 1, 0, "register restore"),
    ("kind field", 7, 10, "repeated receipt read"),
    ("kind length", 8, 10, "payload address"),
    ("capacity", 9, 10, "full column"),
    ("length compare", 10, 5, "full column"),
    ("first guard", 11, 0, "wrong exit"),
    ("kind pointer", 12, 10, "payload address"),
    ("indexed byte", 13, 16, "payload address"),
    ("increment", 14, 10, "length step"),
    ("commit", 15, 10, "length address"),
    ("scheduled source", 16, 10, "receipt footprint"),
    ("indexed word", 22, 0, "column 1"),
    ("assessment tag", 52, 10, "unknown receipt field"),
    ("assessment quantity", 53, 10, "repeated receipt read"),
    ("absent tag", 54, 10, "column 5"),
    ("count select", 55, 12, "column 5"),
    ("count commit", 63, 10, "length address"),
    ("fee select", 66, 12, "column 6"),
    ("fee commit", 74, 10, "length address"),
    ("assessment branch", 75, 24, "receipt footprint"),
    ("account branch", 79, 0, "receipt footprint"),
    ("month branch", 83, 0, "receipt footprint"),
    ("hash field", 86, 10, "repeated receipt read"),
    ("effective shift", 88, 10, "column 7"),
    ("revision compare", 89, 5, "column 7"),
    ("revision select", 91, 12, "column 7"),
    ("presence mask", 93, 16, "column 7"),
    ("flag jump", 94, 0, "column 7"),
    ("mismatch mask", 95, 5, "column 7"),
    ("first growth", 98, 0, "growth target"),
    ("word growth argument", 100, 10, "growth argument"),
    ("word growth", 101, 1, "growth target"),
    ("fee growth", 116, 0, "growth target"),
    ("missing mask", 122, 5, "column 7"),
    ("effective field", 125, 10, "unknown receipt field"),
    ("last guard", 130, 0, "wrong exit"),
    ("flags store", 132, 0, "column 7"),
    ("frame pop", 138, 15, "frame restore"),
    ("return", 139, 5, "return target"),
    ("last growth argument", 140, 10, "growth argument"),
    ("last growth", 141, 0, "growth target"),
)


def read(image_path):
    generator = refill_probe.refill_image.check(image_path)
    code = boundary_storage.code
    image = code.driver.arm.Image(image_path)
    entry, suffix, reader = boundary_storage.FUNCTIONS["push_row"]
    start, words = code._code(image, suffix)
    require(start == entry == ENTRY, "wrong push entry")
    byte, _ = code._code(image, "6RawVechE8grow_oneB7_")
    word, _ = code._code(image, "6RawVecyE8grow_one" + boundary_storage.CRATE)
    require((byte, word) == (0x10003A0F4, 0x100039D40), "wrong push growth destinations")
    helper = code._Reader(start, words)
    reader(helper, {"grow_byte": byte, "grow_word": word})
    helper.done()
    return {"start": start, "words": words, **{key: generator[key] for key in ("setup", "body", "table")}}


def _inputs(machine):
    code = machine.get("words")
    require(type(machine.get("start")) is int and machine["start"] == ENTRY and
            isinstance(code, (tuple, list)) and len(code) == WORDS and
            all(type(w) is int and 0 <= w < 2**32 for w in code), "invalid push input")
    binary = struct.pack("<143I", *code)
    source = SOURCE.read_bytes()
    require(sha256(binary).hexdigest() == INPUT, "changed push input")
    require(sha256(source).hexdigest() == INTERPRETER, "changed local push interpreter")
    return source, binary, *refill_probe._inputs(machine)


def _counts(stream, paths, full=False):
    # The first 76 instructions include the seven common stores and
    # the tag test. The two mismatch exits skip the revision path.
    expected = [0] * WORDS
    for path, count in enumerate(paths):
        dispatch = [range(122, 127), (*range(76, 80), 95, 96, *range(123, 127)),
                    (*range(76, 84), 95, 96, *range(123, 127)), range(76, 95), range(76, 95)][path]
        trace = [*range(76), *dispatch, *range(127, 140)]
        if full:
            # Account for the preceding successful writes, then stop
            # at each selected growth call rather than returning from it.
            for guard, grow in zip(GUARD, GROW, strict=True):
                for pc in [*trace[:trace.index(guard) + 1], grow, grow + 1]:
                    expected[pc] += count
        else:
            for pc in trace:
                expected[pc] += count
    visits = list(struct.unpack("<143Q", refill_probe._read(stream, WORDS * 8)))
    require(visits == expected, "unexpected push control flow")
    return visits


def _synthetic(stream):
    success = _counts(stream, [32] * 5)
    full = _counts(stream, [2] * 5, full=True)
    return {
        "success": success[0], "full": full[0],
        "full_by_column": [full[i + 1] for i in GROW],
        "success_visits": success, "full_visits": full,
        "success_words": sum(v > 0 for v in success),
        "combined_words": sum(a + b > 0 for a, b in zip(success, full, strict=True)),
    }


def _case(stream, trace, seed, rows):
    generator = refill_probe._case(trace, seed, rows)
    columns = {name: sha256() for name in refill_probe.COLUMNS}
    chunks = []
    for lo in range(0, rows, refill_probe.WIDTH):
        hi = min(rows, lo + refill_probe.WIDTH)
        digest = sha256()
        for name, stride in zip(columns, refill_probe.WIDTHS, strict=True):
            data = refill_probe._read(stream, (hi - lo) * stride)
            columns[name].update(data)
            digest.update(data)
        chunks.append([lo, hi, digest.hexdigest()])
    actual = {name: h.hexdigest() for name, h in columns.items()}
    require(chunks == generator["chunks"] and actual == generator["column_sha256"],
            "push and generator columns differ")
    paths = generator["decisions"]
    visits = _counts(stream, [paths["maintenance"], 0, 0, 0, paths["payment"]])
    return {**generator, "chunks": chunks, "column_sha256": actual, "visits": visits,
            "instructions": sum(visits), "visited_words": sum(v > 0 for v in visits)}


def _report(stream, trace):
    synthetic = _synthetic(stream)
    first, *rest = [_case(stream, trace, *case) for case in refill_probe.CASES]
    require(not stream.read(1) and not trace.read(1), "trailing push trace")
    return {**first, "edge_cases": rest, "scratch_patterns": [0xa5, 0x5a], "synthetic": synthetic,
            "execution_edits": {label: reason for label, _, _, reason in EDITS},
            "input_sha256": INPUT, "interpreter_sha256": INTERPRETER,
            "generator_input_sha256": refill_probe.INPUT, "generator_interpreter_sha256": refill_probe.INTERPRETER}


def compare(report, refill_report):
    require(_encode(report["scratch_patterns"]) == _encode(refill_report["scratch_patterns"]),
            "different scratch patterns")
    require(len(report["edge_cases"]) == len(refill_report["edge_cases"]) == 4, "different edge cases")
    for current, previous in zip([report, *report["edge_cases"]],
                                 [refill_report, *refill_report["edge_cases"]], strict=True):
        for field in ("seed", "rows", "receipts_sha256", "states_sha256", "final_state", "draws",
                      "decisions", "sums", "chunks", "live_bytes", "column_sha256"):
            require(_encode(current[field]) == _encode(previous[field]), "different generator " + field)


def _mutations(program, binary):
    baseline = subprocess.check_output([program], input=binary)
    require(len(baseline) == WORDS * 16, "unexpected synthetic push length")
    for label, position, bit, reason in EDITS:
        changed = bytearray(binary)
        changed[4 * position + bit // 8] ^= 1 << (bit % 8)
        out = subprocess.run([program], input=changed, capture_output=True)
        require(out.returncode != 0 and reason.encode() in out.stderr.splitlines(),
                "wrong push rejection for " + label)


def run(machine):
    source, binary, generator, setup = _inputs(machine)
    with TemporaryDirectory(prefix="push-interpreter-") as tmp:
        work = Path(tmp)
        for name, raw in (("generator", generator), ("push", source)):
            (work / (name + ".rs")).write_bytes(raw)
            subprocess.run(["rustc", "--edition=2021", "-D", "warnings", "-C", "opt-level=3",
                            "-C", "overflow-checks=yes", name + ".rs", "-o", name], cwd=work, check=True)
        _mutations(work / "push", binary)
        with (work / "trace").open("w+b") as trace, (work / "columns").open("w+b") as stream:
            subprocess.run([work / "generator"], input=setup, stdout=trace, check=True)
            subprocess.run([work / "push", trace.name], input=binary, stdout=stream, check=True)
            trace.seek(0)
            stream.seek(0)
            report = _report(stream, trace)
    return check(machine, report)


def check(machine, report):
    _inputs(machine)
    require(sha256(_encode(report)).hexdigest() == REPORT, "changed push observations")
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
            require(str(e) == "changed push observations", "wrong push report rejection")
            rejected.append(key)
        else:
            raise ValueError("accepted push observation change " + key)
    return sorted(rejected)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--image", type=Path, required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path, help="new result using trusted local rustc")
    mode.add_argument("--report", type=Path, help="existing report to compare offline")
    p.add_argument("--refill", type=Path, help="previous refill_probe.py report")
    p.add_argument("--controls", action="store_true", help="reject changed report fields")
    args = p.parse_args()
    machine = read(args.image)
    if args.output:
        if args.output.exists():
            p.error("choose a new output file")
        report = run(machine)
    else:
        raw = args.report.read_bytes()
        report = check(machine, json.loads(raw))
        require(raw == _encode(report), "noncanonical push report")
    if args.refill:
        raw = args.refill.read_bytes()
        earlier = refill_probe.check(machine, json.loads(raw))
        require(raw == _encode(earlier), "noncanonical generator report")
        compare(report, earlier)
    if args.controls:
        print("Rejected", len(controls(machine, report)), "push report changes")
    if args.output:
        with args.output.open("xb") as out:
            out.write(_encode(report))
    print("Retail rows", report["rows"], "instructions per pattern", report["instructions"],
          "edge cases", len(report["edge_cases"]), "execution edits", len(report["execution_edits"]))
    print("Synthetic returns", report["synthetic"]["success"], "growth stops", report["synthetic"]["full"])
