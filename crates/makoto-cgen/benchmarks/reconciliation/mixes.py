#!/usr/bin/env python3
"""Measure or replay the seven input mixes for the 7f2d9dfc ARM64 batch fixture."""

import argparse
from dataclasses import dataclass, replace
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys

import paired_stats
from run import compile_commands, encoded, native

HERE = Path(__file__).resolve().parent
READERS = HERE.parents[3] / "formal/native/reconciliation"

# Tie the comparison to the archived release even when the source checkout moves.
SOURCES = {
    "kernel.c": "34a9a68f5948c03661b89c1778b0a7f472a81cb81bdeaafa07f2bf5ec59902d4",
    "oracles.rs": "9e5ed0892610d08f1a4675a9a7662d32065998cd4ee962cd79e9ad45e9aa5e96",
    "selfcheck.rs": "d680abf27302fcf9a551956eec471f1c59278869020dc8859eb4e7e37371c4df",
    "timing.rs": "b04d064a35269e89ef6a2b6c0290e2bfe4ef26ece08e13077ab42f2ea1c6681e",
}
MATCHED = "a02855e57c0af25911333bdd61528c65216078d3827370ae3d94ccd47b6c5884"
HEADROOM = "5421143c3b294257aa81896823704d0ea69f53a44693932f9029c43ae1de5ae8"
OBJECT = "4418bc819164a816c0d2812f8f62b73349f67f4a2f889c9ed0ea51ebd7e1c280"
BASELINE = "13412e5b3f790c796509370ad9cc78cc1c6f2d7f11674b9872dbbb746056bd9e"
BODY = "a668d9f98507ba61996c2cb79c175deec2ecfdc2434e7d3f6d51835e56f4dac6"
PREFIXES = "bd07607de7d2ccf4126ebf6907dbf460f6618b6a9be586857136ed048f49d84b"
MIXES = paired_stats.MIXES
ORDERS = tuple(paired_stats.SLICE)
FILES = [*SOURCES, "kernel.o", "main.rs", "measure", "prefixes.csv", "trials.csv",
         "measurement.log", "report.json", "mixes.py", "mixes_test.py", "run.py"]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def batch(mode, path, *symbols):
    """Read a linked executable with the native image host. It is never run."""
    return native("batch", mode, path, *symbols)


def linked(path):
    return batch("body", path)


def functions(path, *symbols):
    """Read the entry and the instructions of each symbol or *suffix from one copy."""
    return [(entry, bytes.fromhex(code)) for entry, code in json.loads(batch("code", path, *symbols))]


def signed(x, width):
    return x - (1 << width) if x >> (width - 1) else x


@dataclass(frozen=True)
class Fixture:
    source: str
    obj: str
    body: str
    image: str
    reference: str = SOURCES["selfcheck.rs"]

    @property
    def inputs(self):
        return {**SOURCES, "kernel.c": self.source, "kernel.o": self.obj,
                "selfcheck.rs": self.reference}


ORIGINAL = Fixture(SOURCES["kernel.c"], OBJECT, BODY, BASELINE)


def rebuilt_fixture(base):
    return Fixture(ORIGINAL.source, ORIGINAL.obj, ORIGINAL.body, digest(base / "measure"))


def pay_fixture(base):
    return Fixture("cf611c328ddee8dc2663c1761d8ebce83f6fd66ec51689ee3768d1fd1339fa4a",
                   "984e560ee1a97c814aca78ec5eda61264eda90b7082c21e457a408a533c78340",
                   "552280f212008dc3776b6ee8376b908a7703efad72420eb72348055a2b6daf76",
                   digest(base / "measure"))


def room_fixture(base):
    return Fixture("a2254e540238663df8ccd354b8b2bc407216cb98bfcd6ace0095357079e5b516",
                   "2240bfc8569492ca3848916228e0837c42bcfd6ff023f85e03bf0be575770949",
                   "8652be63d4cb0b9f010a14bcbb80fa44d3019305fe16099b977f179ab9bedf52",
                   digest(base / "measure"))


def grouped_fixture(base):
    return Fixture("11bdc49274221238f950ae815608f85978ab16eceac207e597c3452687e1703f",
                   "562edb4166a9c0f31278ec9bb984153237d05d0ef2af24dff301d6a79708759b",
                   "1768043b401f5ac186c5b7737ff9af4bf448d22147db334c06c5b524b5cd195e",
                   digest(base / "measure"))


def count_fixture(base):
    return Fixture("b68ce9c4c69f96713b1be60aeb4ae8afe7c92d1d731ec8d21aba08b102c8dd31",
                   "6138e85537bf49ac4650acd24d43f42201063daa7b2ec0f5310376b61c5e8600",
                   "1e3ec42918302897c0de240cc068e0180907b79e66deb7f875d41d879dc0fee9",
                   digest(base / "measure"))


def carry_fixture(base):
    # Linker metadata can change between builds. Pin the generated C, full
    # object and function bytes. Record the actual primary executable used.
    return Fixture("f6de093164d627c42e26c510a248588587b7ed1208849bee07dd1452b65477dc",
                   "b814d52e502ee2736e089c95a4068d5f2985c7dcfe081e95ece0627ae4ebbf17",
                   "6ba44c13f9527d34173d8b355b6c114f5e1b879f9058d830fee7926a17657832",
                   digest(base / "measure"))


def matching_reference(base, reference=MATCHED, *, templates=None):
    """Apply the payment shortcut and optionally the same batch bound to Rust."""
    templates = templates or HERE
    before = (base / "selfcheck.rs").read_bytes()
    require(sha256(before).hexdigest() == SOURCES["selfcheck.rs"], "different Rust reference")
    start = before.index(b"fn ref_code(")
    end = before.index(b"\n}\n", start) + 3
    after = before[:start] + (templates / "matched.rs").read_bytes() + before[end:]
    require(sha256(after).hexdigest() == MATCHED, "changed matched reference")
    import local_ref
    if reference in (HEADROOM, local_ref.LOCAL, local_ref.DIFFERENCE, local_ref.DELTA):
        # Keep the original checked loop intact as the fallback.
        at = after.index(b"    for i in 0..len {", after.index(b"fn ref_record("))
        after = after[:at] + (templates / "room.rs").read_bytes() + after[at:]
    if reference == local_ref.LOCAL:
        after = local_ref.local_reference(after)
    elif reference == local_ref.DIFFERENCE:
        after = local_ref.difference_reference(after)
    elif reference == local_ref.DELTA:
        after = local_ref.delta_reference(after)
    require(sha256(after).hexdigest() == reference, "changed Rust comparison")
    return after


def check_inputs(base, fixture=ORIGINAL):
    index = json.loads((base / "manifest.json").read_bytes())
    # The primary archive always contains the unmodified control.
    if fixture.reference != SOURCES["selfcheck.rs"]:
        matching_reference(base, fixture.reference)
    wanted_files = {**fixture.inputs, "selfcheck.rs": SOURCES["selfcheck.rs"], "measure": fixture.image,
                    "main.rs": "efd58cf6c62a1c7958d48506e005e1a535462fc51cf2ba24a41792c6837ecd45"}
    for file, wanted in wanted_files.items():
        require(index["files"][file] == digest(base / file) == wanted,
                f"wrong 7f2d9dfc input {file}")
    require(compile_commands(True) == index["commands"], "build flags changed")
    body = linked(base / "measure")
    require(sha256(body).hexdigest() == fixture.body, "baseline body changed")
    return body


def stats(rows):
    ratios = [m / r for m, r in rows]
    return {
        "makoto_ns_per_row": median(m for m, _ in rows) / 1_000_000,
        "rust_ns_per_row": median(r for _, r in rows) / 1_000_000,
        "paired_median": median(ratios),
        "min": min(ratios),
        "max": max(ratios),
        "wins": sum(m < r for m, r in rows),
        "ties": sum(m == r for m, r in rows),
        "by_order": {order: median(r for i, r in enumerate(ratios) if ORDERS[i % 4] == order)
                     for order in ("MR", "RM")},
    }


def summarize(out, samples, *, seen=None, expected_sha256=None, blocks=None):
    require(type(samples) is int and samples > 0 and samples % 4 == 0, "incomplete cycle")
    require(digest(out / "prefixes.csv") == PREFIXES, "unexpected accepted prefix")
    expected = "".join(f"{mix} {samples} pairs, 16 batches per arm, all snapshots agree\n"
                       for mix in MIXES)
    require((out / "measurement.log").read_bytes() == expected.encode("ascii"), "incomplete measurement")
    rows = paired_stats.read_blocks(out / "trials.csv", samples, seen=seen,
                                    expected_sha256=expected_sha256)
    require(list(rows) == MIXES, "unexpected trial fields")
    if blocks is not None:
        blocks.update(rows)
    return {mix: {"wall": stats([row[:2] for row in block]),
                  "cpu": stats([row[2:] for row in block])}
            for mix, block in rows.items()}


def write(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def measure(base, out, samples, body, fixture=ORIGINAL):
    require(platform.system() == "Darwin" and platform.machine() == "arm64", "need Apple ARM64")
    require(check_inputs(base, fixture) == body, "wrong primary batch for measurement")
    out.mkdir()
    for file in SOURCES:
        data = (matching_reference(base, fixture.reference)
                if file == "selfcheck.rs" and fixture.reference != SOURCES[file]
                else (base / file).read_bytes())
        (out / file).write_bytes(data)
        require(digest(out / file) == fixture.inputs[file], f"changed source {file}")
    (out / "main.rs").write_bytes((HERE / "mixes.rs").read_bytes())
    for file in ("mixes.py", "mixes_test.py", "run.py"):
        (out / file).write_bytes((HERE / file).read_bytes())
    commands = compile_commands(True)
    versions = {c[0]: subprocess.check_output([c[0], "--version"], text=True).strip()
                for c in commands}
    cpu = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    for cmd in commands:
        subprocess.run(cmd, cwd=out, check=True)
    require(digest(out / "kernel.o") == fixture.obj, "different C object")
    require(linked(out / "measure") == body, "different linked instructions")
    executable = digest(out / "measure")
    before = os.getloadavg()
    with (out / "measurement.log").open("xb") as log:
        subprocess.run(["./measure", str(samples)], cwd=out, check=True, stdout=log)
    after = os.getloadavg()
    require(digest(out / "measure") == executable, "executable changed during measurement")
    write(out / "report.json", summarize(out, samples))
    write(out / "manifest.json", {
        "samples": samples, "platform": platform.platform(), "cpu": cpu, "versions": versions,
        "load_before": before, "load_after": after, "commands": commands, "baseline": fixture.image,
        "linked_sha256": fixture.body, "files": {name: digest(out / name) for name in FILES},
    })


def replay(out, body, fixture=ORIGINAL, *, seen=None):
    data = json.loads((out / "manifest.json").read_bytes())
    require(data["baseline"] == fixture.image and data["linked_sha256"] == fixture.body, "wrong baseline")
    require(data["commands"] == compile_commands(True), "different build flags")
    require(data["files"] == {name: digest(out / name) for name in FILES}, "archive changed")
    for name, expected in {**fixture.inputs, "main.rs": digest(HERE / "mixes.rs")}.items():
        require(data["files"][name] == expected, f"wrong benchmark input {name}")
    require(linked(out / "measure") == body, "different linked instructions")
    report = summarize(out, data["samples"], seen=seen)
    expected = (json.dumps(report, indent=2, allow_nan=False) + "\n").encode()
    require(expected == (out / "report.json").read_bytes(), "summary disagreement")
    return report, data["samples"]


def slower_profiles(report, samples):
    """Apply the retail wall-time rule separately to every input distribution."""
    failed = []
    for name in MIXES:
        wall = report[name]["wall"]
        if not (wall["paired_median"] < 1.0 and 2 * wall["wins"] > samples):
            failed.append(name)
    return failed


def select_fixture(parser):
    import local_ref

    group = parser.add_mutually_exclusive_group()
    group.add_argument("--pay", action="store_true", help="use the 1162-goal payment fixture")
    group.add_argument("--room", action="store_true", help="use the 1635-goal batch capacity fixture")
    group.add_argument("--grouped", action="store_true", help="use the 1633-goal grouped fixture")
    group.add_argument("--count", action="store_true", help="use the 1633-goal count-first fixture")
    group.add_argument("--delta", action="store_true", help="use the deferred maintenance fixture")
    group.add_argument("--carry", action="store_true", help="use the 839-goal carry fixture")
    group.add_argument("--rebuilt", action="store_true",
                       help="use a locally relinked original with the same object and batch bytes")
    control = parser.add_mutually_exclusive_group()
    control.add_argument("--matched", action="store_true",
                         help="give Rust the same payment validation order as --pay")
    control.add_argument("--headroom", action="store_true",
                         help="also give Rust the same once-per-batch capacity test")
    control.add_argument("--local", action="store_true",
                         help="also accumulate locally in Rust and write back once per call")
    control.add_argument("--difference", action="store_true",
                         help="also use the maintenance subtraction check in Rust")
    control.add_argument("--rust-delta", action="store_true",
                         help="also defer maintenance fields in Rust")
    args = parser.parse_args()
    reference = next((value for flag, value in (
        (args.matched, MATCHED), (args.headroom, HEADROOM),
        (args.local, local_ref.LOCAL), (args.difference, local_ref.DIFFERENCE),
        (args.rust_delta, local_ref.DELTA)) if flag), None)
    create = next((fn for flag, fn in (
        (args.pay, pay_fixture), (args.room, room_fixture),
        (args.grouped, grouped_fixture), (args.count, count_fixture)) if flag), None)
    if args.delta:
        import delta
        create = delta.fixture
    if create:
        fixture = create(args.baseline)
        return args, replace(fixture, reference=reference) if reference else fixture
    if reference:
        parser.error("select --pay, --room, --grouped, --count or --delta for a specialized Rust control")
    if args.carry:
        return args, carry_fixture(args.baseline)
    return args, rebuilt_fixture(args.baseline) if args.rebuilt else ORIGINAL


def recipe():
    drivers = {name: value for name, value in SOURCES.items() if name.endswith(".rs")}
    drivers["main.rs"] = "efd58cf6c62a1c7958d48506e005e1a535462fc51cf2ba24a41792c6837ecd45"
    return dict(drivers=drivers, plain=compile_commands(False), thread=compile_commands(True))


def main():
    if sys.argv[1:] == ["--recipe"]:
        sys.stdout.buffer.write(encoded(recipe()))
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="primary run directory from run.py")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", type=Path, help="new measurement directory")
    group.add_argument("--replay", type=Path, help="check existing archive without running binaries")
    # File-oriented observations for the native archive readers. These
    # use the very same independent references as fresh measurements.
    group.add_argument("--check-inputs", action="store_true", help=argparse.SUPPRESS)
    group.add_argument("--reference", action="store_true", help=argparse.SUPPRESS)
    group.add_argument("--fixture", action="store_true", help=argparse.SUPPRESS)
    group.add_argument("--profiles", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--templates", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--samples", type=int, help="pairs per mix, multiple of four, default 120")
    parser.add_argument("--require-faster", action="store_true",
                        help="require a lower elapsed median ratio and majority of wins in every profile")
    args, fixture = select_fixture(parser)
    if args.templates and not args.reference:
        parser.error("--templates requires --reference")
    if args.reference:
        sys.stdout.buffer.write(matching_reference(args.baseline, fixture.reference, templates=args.templates))
        return
    if args.fixture:
        print(json.dumps(dict(image_sha256=fixture.image, object_sha256=fixture.obj, c_sha256=fixture.source,
                              function_sha256=fixture.body, reference=fixture.reference, headroom=HEADROOM)))
        return
    body = check_inputs(args.baseline, fixture)
    if args.check_inputs:
        sys.stdout.buffer.write(body)
        return
    if args.profiles:
        report, samples = replay(args.profiles, body, fixture)
        print(json.dumps(dict(samples=samples, slower=slower_profiles(report, samples))))
        return
    # A standalone slice comparison also has a primary chain. Exclude its
    # clocks just as the multi-control study readers do.
    primary = json.loads((args.baseline / "manifest.json").read_bytes())
    trials = args.baseline / "trials.csv"
    require(primary["thread_cpu"] is True and primary["files"]["trials.csv"] == digest(trials),
            "changed primary timing data")
    seen = set()
    require(list(paired_stats.read_blocks(trials, primary["samples"], seen=seen)) == ["chain"],
            "expected primary chain")
    if args.out:
        n = 120 if args.samples is None else args.samples
        if n <= 0 or n % 4:
            parser.error("samples must be a positive multiple of four")
        measure(args.baseline, args.out, n, body, fixture)
    elif args.samples is not None:
        parser.error("--samples requires --out")
    output = args.out or args.replay
    report, samples = replay(output, body, fixture, seen=seen)
    for mix, result in report.items():
        print(mix, *(f"{clock} {s['paired_median']:.4f} ({s['wins']} wins)"
                     for clock, s in result.items()))

    if args.require_faster:
        failed = slower_profiles(report, samples)
        if failed:
            print("Makoto did not beat Rust columns on " + ", ".join(failed), file=sys.stderr)
            raise SystemExit(2)


if __name__ == "__main__":
    main()
