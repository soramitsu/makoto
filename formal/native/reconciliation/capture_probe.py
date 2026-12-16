#!/usr/bin/env python3
"""Observe the measured Rust driver on Darwin ARM64 or recheck a retained report.

Run from a trusted checkout. --run names the original delta-run directory.
--output compiles a new Rust probe and the exact generated kernel.c in a
private temporary directory. Clang must reproduce the measured object.
--report reads data only. Add --independent to regenerate a million rows
and all four prefix ledgers from the original seed. Both modes check
all 13 defect classes on each receipt kind and two no-op assignments.
"""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

PROBE = Path(__file__).with_suffix(".rs")
SOURCES = {
    "main.rs": "efd58cf6c62a1c7958d48506e005e1a535462fc51cf2ba24a41792c6837ecd45",
    "selfcheck.rs": "d680abf27302fcf9a551956eec471f1c59278869020dc8859eb4e7e37371c4df",
    "oracles.rs": "9e5ed0892610d08f1a4675a9a7662d32065998cd4ee962cd79e9ad45e9aa5e96",
    "timing.rs": "b04d064a35269e89ef6a2b6c0290e2bfe4ef26ece08e13077ab42f2ea1c6681e",
    "kernel.c": "8bd21e638c282d3d24c594aca5689c491825eb88d92691ae94df3b6423877a74",
}
OBJECT = "38613d42f51d0e580991e90767e88dff228555a3baa177b65b7fdab1bf71330b"
CC_FLAGS = ["-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin"]
RUSTC = "rustc 1.97.1 (8bab26f4f 2026-07-14)"
HOST = "aarch64-apple-darwin"
FLAGS = ["--edition=2021", "--cfg", "inline_port", "--cfg", "thread_cpu",
         "-C", "opt-level=3", "-C", "codegen-units=1", "-C", "lto=fat", "-C", "link-arg=kernel.o"]
LAYOUT = {"receipt_bytes": 160, "receipt_offsets": [0, 16, 64, 72, 80, 88, 96, 104, 112, 120, 121],
          "assessment_payload": 24, "assessment_offsets": [0, 8, 16, 24, 32],
          "capture_bytes": 8, "header_bytes": 192, "vector_offsets": list(range(0, 192, 24)),
          "capacity_pointer_length": [0, 8, 16]}
NAMES = ("kind", "scheduled", "collected", "waived", "count", "assessed_count", "assessed_fee", "flags")
WIDTHS = (1, 8, 8, 8, 8, 8, 8, 1)
SEED = 0x0123456789ABCDEF
ROWS = 1_000_000
MASK = (1 << 64) - 1
# Pin the independently generated reference digest, including column hashes
# and all seven sums. A full build also checks every live byte directly.
RETAIL_SHA256 = "8b5c0ffa4b9ce53291c07f10d1de4a8802733df2142c984e22e5903e1556fb20"
PROBE_SHA256 = "7b0f16ad1af9f2fd7ae0c945bb38a06b15ed25059bff532690911d666acaa9b3"
STOPS = (65_534, 65_535, 65_536, 999_999)
PREFIXES = [
    [13026, 5540300, 5256791, 283509, 52508, 105119, 701360],
    [13026, 5540300, 5256791, 283509, 52509, 105120, 701360],
    [13026, 5540300, 5256791, 283509, 52510, 105123, 701390],
    [199782, 83800600, 79651843, 4148757, 800217, 1599863, 10690050],
]


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("ascii")


def _require(condition, label):
    if not condition:
        raise ValueError("capture probe " + label)


def _sources(run):
    files = {}
    for name, pin in SOURCES.items():
        path = run / name
        _require(path.is_file() and not path.is_symlink(), "missing or indirect " + name)
        data = path.read_bytes()
        _require(_digest(data) == pin, "different " + name)
        files[name] = data
    return files


def _sizes():
    boundaries = {2**i + j for i in range(20) for j in (-1, 0, 1)}
    return sorted(boundaries | {65534, 131070, 999999, ROWS})


def _capacity(n):
    # Byte vectors start with eight slots. The other six start with four.
    if n == 0:
        return [0] * 8
    rounded = 1 << (n - 1).bit_length()
    return [max(8 if width == 1 else 4, rounded) for width in WIDTHS]


def _summary(columns):
    n = len(columns[0])
    _require([len(c) for c in columns] == [w*n for w in WIDTHS], "column lengths")
    return {"rows": n, "bytes": sum(map(len, columns)), "capacities": _capacity(n),
            "sha256": {name: _digest(c) for name, c in zip(NAMES, columns, strict=True)}}


def _status(kind, s, c, w, n, assessed, fee, flags):
    if c+w != s:
        return 1
    if kind == 0:
        return 0 if n == 0 and flags == 4 else 2
    return 0 if w == 0 and n > 0 and flags == 11 and (n, c) == (assessed, fee) else 3


def _edges():
    """Independent rule table over the probe's small input product."""
    hi = 1 << 63
    amounts = [
        (0, 0, 0, 0, 0, 0),
        (MASK, MASK, 0, MASK, MASK, MASK),
        (MASK, 0, MASK, 0, hi, MASK),
        (MASK, hi, hi-1, 0, MASK, hi),
        (0, MASK, 1, MASK, MASK, 0),
        (1, 1, 0, MASK, MASK-1, 1),
        (hi, hi, 0, 1, 1, hi+1),
        (0, 0, 0, 1, 1, 0),
    ]
    columns = [bytearray() for _ in NAMES]
    codes = bytearray()
    for kind in (0, 1):
        for bits in range(8):
            for different in range(8 if bits & 2 else 1):
                flags = bits + (8 if bits & 2 and different == 0 else 0)
                for s, c, w, n, assessed, fee in amounts:
                    if not bits & 2:
                        assessed, fee = 0, 0
                    values = (kind, s, c, w, n, assessed, fee, flags)
                    for dest, v, width in zip(columns, values, WIDTHS, strict=True):
                        dest.extend(v.to_bytes(width, "little"))
                    codes.append(_status(*values))
    _require(len(codes) == 576, "projection case count")
    report = _summary(columns)
    report.update(flags=sorted(set(columns[-1])), refusal_sha256=_digest(codes),
                  outcomes={str(k): v for k, v in Counter(codes).items()})
    return columns, codes, report


def _draws():
    state = SEED
    while True:
        state ^= state >> 12
        state ^= (state << 25) & MASK
        state ^= state >> 27
        yield state * 0x2545F4914F6CDD1D & MASK


def _retail():
    """Derive backing bytes from the original seed with unbounded Python sums."""
    columns = [bytearray(w*ROWS) for w in WIDTHS]
    kind, scheduled, collected, waived, count, ac, af, flags = columns
    draws = _draws()
    store = struct.Struct("<Q").pack_into
    prefixes = []
    maintenance = debits = credits = waivers = payments = qualifying = fees = 0
    for i in range(ROWS):
        if i in STOPS:
            prefixes.append([maintenance, debits, credits, waivers, payments, qualifying, fees])
        pos = 8*i
        if next(draws) % 5:
            n = next(draws) % 3 + 1
            c = n * 10 if next(draws) % 3 else 0
            kind[i], flags[i] = 1, 11
            store(count, pos, n)
            store(ac, pos, n)
            store(af, pos, c)
            store(scheduled, pos, c)
            payments += 1
            qualifying += n
            fees += c
        else:
            s = (100, 200, 300, 500, 1000)[next(draws) % 5]
            c = s if next(draws) % 10 else next(draws) % s
            flags[i] = 4
            store(scheduled, pos, s)
            store(waived, pos, s-c)
            maintenance += 1
            debits += s
            credits += c
            waivers += s-c
        store(collected, pos, c)
    totals = [maintenance, debits, credits, waivers, payments, qualifying, fees]
    return columns, dict(_summary(columns), sums=totals, seed=hex(SEED)), prefixes


def _refusals(prefixes):
    return [{"index": pos, "lo": pos - pos % 65535, "accepted": pos % 65535,
             "code": code, "retry_accepted": 0, "retry_code": code, "sums": totals.copy()}
            for pos, totals in zip(STOPS, prefixes, strict=True) for code in (1, 2, 3)]


def _defects():
    """The column changes under selfcheck.rs corrupt, in defect order.

    Rows 48 and 0 are the first waived maintenance and first payment in
    the independent seed trace. Together they raise all seven balances.
    The original receipt index still identifies the kind on a kind swap.
    """
    opening = [1, 100, 66, 34, 1, 1, 10]
    cases = []
    for index, base, edits in [
        (48, [0, 100, 66, 34, 0, 0, 0, 4], [
            dict(scheduled=101), dict(collected=67), dict(waived=35),
            dict(flags=5), dict(flags=0), dict(count=1), dict(scheduled=99),
            dict(flags=14), dict(count=1), dict(flags=5), dict(flags=0),
            dict(kind=1), dict(count=MASK),
        ]),
        (0, [1, 10, 10, 0, 1, 1, 10, 11], [
            dict(scheduled=11), dict(collected=11), dict(waived=1),
            dict(flags=10), dict(flags=15), dict(count=0),
            dict(assessed_count=0, assessed_fee=0, flags=1),
            dict(assessed_count=2), dict(assessed_fee=11),
            dict(flags=3), dict(flags=3), dict(kind=0), dict(flags=3),
        ]),
    ]:
        _require(len(edits) == 13 and _status(*base) == 0, "defect table")
        for defect, edit in enumerate(edits):
            row = base.copy()
            for field, value in edit.items():
                row[NAMES.index(field)] = value
            code = _status(*row)
            _require(code != 0, "ineffective retail defect")
            cases.append(dict(index=index, defect=defect, row=row, accepted=0, code=code,
                              sums=opening.copy(), retry_accepted=0, retry_code=code,
                              retry_sums=opening.copy()))
    # Assignment to the current account or revision changes no field.
    noops = [dict(defect=i, account=a, revision=r, accepted=1, code=0,
                  sums=[1, 100, 66, 34, 2, 2, 20]) for i, a, r in [(9, 8, 1), (10, 7, 2)]]
    return dict(opening=opening, refusals=cases, noops=noops)


def _meta():
    growth = [[n, _capacity(n)[0], _capacity(n)[1]] for n in _sizes()]
    return {"rustc": RUSTC, "host": HOST, "flags": FLAGS.copy(), "sources": SOURCES.copy(),
            "cc_flags": CC_FLAGS.copy(), "kernel_object_sha256": OBJECT,
            "probe_sha256": PROBE_SHA256, "layout": deepcopy(LAYOUT),
            "growth_rows_byte_capacity_word_capacity": growth}


def _observation(stream):
    """Check the Rust stream directly against regenerated bytes. No address is published."""
    def line(expected, name):
        _require(stream.readline(512) == (expected + "\n").encode("ascii"), name)

    def words(expected, name):
        line(json.dumps(expected), name)

    def block(columns):
        words(_capacity(len(columns[0])), "capacity")
        for name, expected in zip(NAMES, columns, strict=True):
            _require(stream.read(len(expected)) == expected, name + " bytes")

    for name in ("receipt_offsets", "vector_offsets", "assessment_offsets"):
        words(LAYOUT[name], name)
    columns, codes, edges = _edges()
    block(columns)
    _require(stream.read(len(codes)) == codes, "refusal codes")
    for n in _sizes():
        line(f"{n} {json.dumps(_capacity(n))}", "growth at " + str(n))
    expected, retail, prefixes = _retail()
    block(expected)
    words(retail["sums"], "ledger sums")
    refusals = _refusals(prefixes)
    for case in refusals:
        words([case["index"], case["lo"], case["accepted"], case["code"],
               case["retry_accepted"], case["retry_code"], *case["sums"]], "rejected row or retry")
    defects = _defects()
    words(defects["opening"], "defect opening sums")
    for case in defects["refusals"]:
        words([case["index"], case["defect"], case["row"], case["accepted"], case["code"],
               case["sums"], case["retry_accepted"], case["retry_code"], case["retry_sums"]],
              "corrupted row or retry")
    for case in defects["noops"]:
        words([case["defect"], case["account"], case["revision"], case["accepted"],
               case["code"], case["sums"]], "unchanged payment")
    _require(stream.read(1) == b"", "unexpected probe bytes")
    return {**_meta(), "edges": edges, "retail": retail, "refusals": refusals, "defects": defects}


def _trusted_probe():
    source = PROBE.read_bytes()
    _require(_digest(source) == PROBE_SHA256, "local Rust observer changed")
    return source


def build(run):
    """Compile only the trusted observer and exact source bytes checked above."""
    sources = _sources(run)
    probe = _trusted_probe()
    version = subprocess.check_output(["rustc", "-vV"], text=True).splitlines()
    _require(version[0] == RUSTC and "host: " + HOST in version, "different rustc or host")
    with TemporaryDirectory(prefix="capture-observer-") as tmp:
        work = Path(tmp)
        for name, data in sources.items():
            (work / name).write_bytes(data)
        (work / PROBE.name).write_bytes(probe)
        subprocess.run(["clang", *CC_FLAGS, "-c", "kernel.c", "-o", "kernel.o"], check=True, cwd=work)
        _require(_digest((work / "kernel.o").read_bytes()) == OBJECT, "different freshly built object")
        subprocess.run(["rustc", *FLAGS, PROBE.name, "-o", "observe"], check=True, cwd=work)
        with (work / "data").open("w+b") as f:
            subprocess.run([work / "observe"], stdout=f, check=True, cwd=work)
            f.seek(0)
            report = _observation(f)
    return check(run, report)


def check(run, report, independent=False):
    """Replay a retained report without a compiler or any external process."""
    _sources(run)
    _trusted_probe()
    _require(type(report) is dict and type(report.get("retail")) is dict, "report schema")
    retail = report["retail"]
    _require(_digest(_encode(retail)) == RETAIL_SHA256, "retail digests or sums")
    if independent:
        _, regenerated, prefixes = _retail()
        _require(_encode(regenerated) == _encode(retail) and prefixes == PREFIXES, "retail regeneration")
    expected = {**_meta(), "edges": _edges()[2], "retail": retail,
                "refusals": _refusals(PREFIXES), "defects": _defects()}
    _require(_encode(report) == _encode(expected), "layout, growth or projection")
    return expected


def controls(run, report):
    """Exercise report and source validation on disposable data only."""
    check(run, report)
    rejected = []

    def reject(label, expected, directory, altered):
        try:
            check(directory, altered)
        except ValueError as error:
            _require(expected in str(error), "wrong rejection " + label)
            rejected.append(label)
        else:
            raise ValueError("accepted " + label)

    for label, path, replacement in [
        ("column stride", ("layout", "vector_offsets", 1), 16),
        ("receipt tag", ("layout", "receipt_offsets", 1), 24),
        ("payload", ("layout", "assessment_payload"), 16),
        ("pointer", ("layout", "capacity_pointer_length", 1), 16),
        ("capture", ("layout", "capture_bytes"), 16),
        ("capacity", ("growth_rows_byte_capacity_word_capacity", 1, 1), 4),
        ("growth length type", ("growth_rows_byte_capacity_word_capacity", 1, 0), True),
        ("flag byte", ("edges", "sha256", "flags"), "0"*64),
        ("refusal", ("edges", "outcomes", "3"), 0),
        ("mixed width", ("edges", "sha256", "count"), report["edges"]["sha256"]["kind"]),
        ("retail extent", ("retail", "rows"), ROWS-1),
        ("retail data", ("retail", "sha256", "scheduled"), report["retail"]["sha256"]["collected"]),
        ("ledger", ("retail", "sums", 0), report["retail"]["sums"][0] + 1),
        ("kernel", ("kernel_object_sha256",), "0"*64),
        ("refusal index", ("refusals", 3, "index"), 65534),
        ("local count", ("refusals", 3, "accepted"), 65535),
        ("retry code", ("refusals", 5, "retry_code"), 0),
        ("prefix totals", ("refusals", 11, "sums", 2), 0),
        ("defect opening", ("defects", "opening", 3), 0),
        ("defect missing", ("defects", "refusals"), report["defects"]["refusals"][:-1]),
        ("defect duplicate", ("defects", "refusals", 10, "defect"), 9),
        ("defect origin", ("defects", "refusals", 9, "index"), 0),
        ("defect projection", ("defects", "refusals", 6, "row", 1), 100),
        ("defect accepted", ("defects", "refusals", 20, "accepted"), 1),
        ("defect kind swap", ("defects", "refusals", 24, "code"), 3),
        ("defect totals", ("defects", "refusals", 4, "sums", 6), 0),
        ("defect retry", ("defects", "refusals", 25, "retry_code"), 0),
        ("defect retry progress", ("defects", "refusals", 8, "retry_accepted"), 1),
        ("defect retry totals", ("defects", "refusals", 2, "retry_sums", 0), 2),
        ("matched account", ("defects", "noops", 0, "account"), 7),
        ("matched revision", ("defects", "noops", 1, "revision"), 1),
        ("matched payment", ("defects", "noops", 1, "code"), 3),
        ("matched credit", ("defects", "noops", 0, "sums", 6), 10),
    ]:
        altered = deepcopy(report)
        parent = altered
        for part in path[:-1]:
            parent = parent[part]
        parent[path[-1]] = replacement
        reason = "retail digests" if path[0] == "retail" else "layout, growth or projection"
        reject(label, reason, run, altered)
    sources = _sources(run)
    with TemporaryDirectory(prefix="capture-edits-") as tmp:
        work = Path(tmp)
        for name, data in sources.items():
            (work / name).write_bytes(data)
        check(work, report)
        for name, data in sources.items():
            (work / name).write_bytes(data + b" ")
            reject(name, "different " + name, work, report)
            (work / name).write_bytes(data)
    return rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path, help="new report from local Clang and rustc")
    mode.add_argument("--report", type=Path, help="offline data from an earlier build")
    parser.add_argument("--independent", action="store_true", help="regenerate the full retail stream offline")
    parser.add_argument("--controls", action="store_true")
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
        _require(_encode(data) == raw, "noncanonical report")
    print("Checked", data["edges"]["rows"], "edge cases and", data["retail"]["rows"], "retail rows")
    print("Checked", len(data["defects"]["refusals"]), "defects with retries and",
          len(data["defects"]["noops"]), "unchanged payments")
    if args.controls:
        print("Rejected", len(controls(args.run, data)), "mutations")
