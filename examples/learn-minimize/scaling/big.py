#!/usr/bin/env python3
"""Measure whole `kamotsu learn --minimize` runs on Makoto objectives over
arbitrary-precision integers.

    python3 -S big.py KAMOTSU [PREVIOUS-KAMOTSU]

This writes a package whose minima lie at pseudorandom inputs of 64, 1024 and
16384 bits, then runs each search with an exact threshold. Neither binary
receives the location of a minimum. Each process also checks the package, with
saved proofs after a warm-up. The row `(checks only)` stops after one call and
shows that share. Time and peak
memory come from /usr/bin/time -l, which needs macOS or BSD.

The native prover limits constants in linear claims to 128 bits, so the
distances to larger centers go through helpers with contracts of their own.
"""
import json
import os
import random
import re
import subprocess
import sys
import tempfile

SIZES = (64, 1024, 16384)
PROBES = 256


def package(root):
    sys.set_int_max_str_digits(0)
    rng = random.Random(20261222)
    word = lambda bits: rng.getrandbits(bits - 1) | 1 << (bits - 1)
    floor = -word(120)
    code = ["""pub fn magnitude(d: BigInt) -> BigInt { if d < 0 { -d } else { d } }

pub fn tread(d: BigInt) -> BigInt {
    let step = magnitude(d) / 10007;
    if step < 0 { 0 } else { step }
}
"""]
    spec = [f"pub const FLOOR: BigInt = {floor};\n"]
    contracts = ["""
pub fn magnitude(d: BigInt) -> BigInt ensures result >= 0;
pub fn tread(d: BigInt) -> BigInt ensures result >= 0;
"""]
    examples = ["""
example magnitude(-3) admits 3;
example magnitude(3) forbids -3;
example tread(-20015) admits 2;
example tread(5) forbids -1;
"""]
    goals = {}
    for n in SIZES:
        c, d = word(n), word(n)
        spec.append(f"pub const C{n}: BigInt = {c};\npub const D{n}: BigInt = {d};\n")
        code.append(f"""
pub fn bowl_{n}(x: BigInt) -> BigInt {{
    let d = x + C{n};
    d * d + FLOOR
}}

pub fn distance_{n}(x: BigInt) -> BigInt {{ magnitude(x - C{n}) + FLOOR }}

pub fn steps_{n}(x: BigInt) -> BigInt {{ tread(x - C{n}) + FLOOR }}

pub fn ridge_{n}(x: BigInt, y: BigInt) -> BigInt {{
    let along = magnitude(x + y - C{n} - C{n});
    let across = magnitude(x - y - D{n} - D{n});
    along + 9 * across + FLOOR
}}
""")
        contracts.append(f"""
pub fn bowl_{n}(x: BigInt) -> BigInt ensures result == (x + C{n}) * (x + C{n}) + FLOOR;
pub fn distance_{n}(x: BigInt) -> BigInt ensures result >= FLOOR;
pub fn steps_{n}(x: BigInt) -> BigInt ensures result >= FLOOR;
pub fn ridge_{n}(x: BigInt, y: BigInt) -> BigInt ensures result >= FLOOR;
""")
        examples.append(f"""
example bowl_{n}({-c}) admits FLOOR;
example distance_{n}({c}) admits FLOOR;
example steps_{n}({c}) admits FLOOR;
example ridge_{n}({c + d}, {c - d}) admits FLOOR;
""")
        for name in ("bowl", "distance", "steps", "ridge"):
            examples.append(f"example {name}_{n}({'0, 0' if name == 'ridge' else '0'}) forbids {floor - 1};\n")
            goals[f"{name}_{n}"] = floor
    code.append("""
pub fn endless(x: BigInt, y: BigInt) -> BigInt { FLOOR - 3 * x + y }

pub fn needle(x: BigInt) -> BigInt { if x == C64 { FLOOR } else { 0 } }
""")
    contracts.append("""
pub fn endless(x: BigInt, y: BigInt) -> BigInt ensures result == FLOOR - 3 * x + y;
pub fn needle(x: BigInt) -> BigInt
    ensures x == C64 ==> result == FLOOR
    ensures x != C64 ==> result == 0;
""")
    examples.append(f"""
example endless(0, 5) admits {floor + 5};
example endless(0, 5) forbids FLOOR;
example needle(C64) admits FLOOR;
example needle(0) forbids FLOOR;
""")
    goals.update(endless=None, needle=floor)
    os.mkdir(os.path.join(root, "src"))
    for name, text in {
        "Kamotsu.toml": """[package]
name = "bigsearch"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["cost"]
""",
        "src/cost.mkt": "".join(code),
        "src/cost.spec.mkt": "".join(spec + contracts + examples),
    }.items():
        with open(os.path.join(root, name), "w") as f:
            f.write(text)
    return goals


def run(binary, root, item, goal, probes=PROBES):
    command = ["/usr/bin/time", "-l", binary, "--message-format", "json", "--package", root,
               "learn", "--item", f"cost::{item}", "--minimize", "--probes", str(probes)]
    if goal is not None:
        command += ["--at-most", str(goal)]
    done = subprocess.run(command, capture_output=True, text=True)
    wall, *cpu = map(float, re.search(r"([\d.]+) real +([\d.]+) user +([\d.]+) sys", done.stderr).groups())
    peak = re.search(r"(\d+)\s+maximum resident set size", done.stderr)
    records = [json.loads(line) for line in done.stdout.splitlines()]
    reports = [r["report"] for r in records if r["kind"] == "learn"]
    if not reports:
        sys.exit(f"{item} failed:\n{done.stdout[-2000:]}\n{done.stderr[-2000:]}")
    report = reports[0]
    if goal is not None:
        assert int(report["best"]["value"]) >= goal
    widest = max(int(x).bit_length() for o in report["model"]["observations"] for x in o["input"])
    hit = {True: "yes", False: "no", None: "-"}[report["target_met"]]
    return f"{hit} | {report['evaluations']} | {widest} | {sum(cpu):.2f} | {wall:.2f} | {int(peak[1]) / 2**20:.0f}"


def main():
    binaries = [os.path.abspath(path) for path in sys.argv[1:]]
    if not binaries:
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as root:
        goals = package(root)
        print("| Objective | Search | Minimum reached | Calls | Widest input, bits | CPU s | Elapsed s | Peak MiB |")
        print("| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |")
        for binary in binaries:
            run(binary, root, "needle", None, 1)
        for binary, name in zip(binaries, ("current", "previous")):
            print(f"| (checks only) | {name} | {run(binary, root, 'needle', None, 1)} |", flush=True)
        for item, goal in goals.items():
            for binary, name in zip(binaries, ("current", "previous")):
                print(f"| `{item}` | {name} | {run(binary, root, item, goal)} |", flush=True)


main()
