#!/usr/bin/env python3
"""Does a guide from `learn --item F --max-error N` save calls to F?

    python3 -S fitted.py KAMOTSU [--set tune|holdout] [--tolerance 0.05] [--jobs N] > trials.csv
    python3 -S fitted.py --summary [trials.csv]

Every instance is a new Makoto package with a pseudorandom minimum. For each
training size the script fits `F_learned` to that many random inputs. It then
minimizes F alone and with the fitted guide, for two exact thresholds.
Training needs inputs and costs of at most 32 bits, so these are `i16` inputs
and `i32` costs. The tolerance is a share of the true range from the starting
cost to the minimum. Users rarely know that range, which favors the guide.

`F` is mirrored in Python, and every reported cost must agree with it.
"""
import argparse
import csv
import gzip
import json
import os
import random
import subprocess
import sys
import tempfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ARCHIVE = Path(__file__).with_name("big") / "fitted.csv.gz"
FAMILIES = ("quadratic", "distance", "asymmetric", "waves", "steps", "penalty", "rotated", "crossed", "parabola", "needle")
PAIRED = ("rotated", "crossed", "parabola")
SIZES = (16, 64)
LEVELS = ("99%", "exact")
BUDGET = 256
FIELDS = ["family", "dimensions", "case", "level", "search", "model", "training", "training_hit", "calls", "hit"]


LIMIT = 1000000


def size(d):
    return min(abs(d), LIMIT)


# Each helper has a Makoto body and its Python meaning. All results lie in
# 0..=top, which is what the prover needs to bound their sums.
HELPERS = {
    "size": ("d: i64", f"if d < 0 {{ if d < -{LIMIT} {{ {LIMIT} }} else {{ -d }} }} else {{ if d > {LIMIT} {{ {LIMIT} }} else {{ d }} }}",
             size, LIMIT, "-3", 3),
    "square": ("d: i64", "let a = size(d);\n    let s = a * a / 1024;\n    if s < 0 { 0 } else { if s > 40000000 { 40000000 } else { s } }",
               lambda d: min(size(d) ** 2 // 1024, 40000000), 40000000, "-64", 4),
    "bend": ("d: i64", "let a = size(d);\n    let s = a * a / 65536;\n    if s < 0 { 0 } else { if s > 100000 { 100000 } else { s } }",
             lambda d: min(size(d) ** 2 // 65536, 100000), 100000, "-512", 4),
    "wave": ("d: i64", "let r = size(d) % 512;\n    if r < 0 { 0 } else { if r > 256 { (512 - r) * 4 } else { r * 4 } }",
             lambda d: min(size(d) % 512, 512 - size(d) % 512) * 4, 1024, "-500", 48),
    "tread": ("d: i64", "let t = size(d) / 997;\n    if t < 0 { 0 } else { if t > 1100 { 1100 } else { t } }",
              lambda d: size(d) // 997, 1100, "-2000", 2),
    "wall": ("d: i64, low: i64, high: i64", "if d > low { if d < high { 15000 } else { 0 } } else { 0 }",
             lambda d, low, high: 15000 if low < d < high else 0, 15000, "5, 1, 9", 15000),
    "miss": ("d: i64", "if d == 0 { 0 } else { 1000 }", lambda d: 1000 if d else 0, 1000, "1", 1000),
}


class Objective:
    """One cost over the offsets d0, d1, ... Makoto and Python share its terms."""

    def __init__(self, family, d, case, which):
        rng = random.Random(f"fitted {which} {family} {d} {case}")
        self.d = d
        self.center = [rng.randint(-30000, 30000) for _ in range(d)]
        self.floor = rng.randint(-10**6, 10**6)
        axes = [f"d{i}" for i in range(d)]
        pairs = list(zip(axes, axes[1:]))
        if family == "quadratic":
            terms = [f"square({x})" for x in axes]
        elif family == "distance":
            terms = [f"size({x})" for x in axes]
        elif family == "asymmetric":
            # a |d| + b d with b < a has different slopes on the two sides.
            terms = []
            for x in axes:
                a = rng.randint(2, 20)
                terms.append(f"size({x}) * {a} + {x} * ({rng.randint(1 - a, a - 1)})")
        elif family == "waves":
            terms = [f"square({x}) + wave({x})" for x in axes]
        elif family == "steps":
            terms = [f"tread({x})" for x in axes]
        elif family == "penalty":
            terms = []
            for x in axes:
                low = rng.randint(200, 3000)
                high = low + rng.randint(500, 8000)
                if rng.random() < 0.5:
                    low, high = -high, -low
                terms.append(f"size({x}) + wall({x}, {low}, {high})")
        elif family in ("rotated", "crossed"):
            name = "square" if family == "rotated" else "size"
            terms = [f"{name}({' + '.join(axes)})"] + [f"{name}({a} - {b}) * {rng.randint(4, 20)}" for a, b in pairs]
        elif family == "parabola":
            terms = ["size(d0)"] + [f"size({b} - bend({a})) * 5" for a, b in pairs]
        else:
            terms = [f"miss({' + '.join(f'size({x})' for x in axes)})"]
        self.total = " + ".join(terms)
        self.code = compile(self.total, family, "eval")
        self.names = {name: h[2] for name, h in HELPERS.items()}

    def cost(self, x):
        scope = {f"d{i}": x - c for i, (x, c) in enumerate(zip(x, self.center))}
        total = eval(self.code, self.names, scope)
        assert 0 <= total < 2**30
        return total + self.floor

    def write(self, root):
        names = [f"x{i}" for i in range(self.d)]
        inputs = ", ".join(f"{x}: i16" for x in names)
        used = [n for n in HELPERS if n + "(" in self.total or n == "size"]
        code, spec = [], []
        for name in used:
            args, body, meaning, top, sample, value = HELPERS[name]
            assert meaning(*eval(f"({sample},)")) == value
            code.append(f"pub fn {name}({args}) -> i64 {{\n    {body}\n}}\n")
            spec.append(f"pub fn {name}({args}) -> i64 ensures 0 <= result ensures result <= {top};\n"
                        f"example {name}({sample}) admits {value};\nexample {name}({sample}) forbids {top + 1};\n")
        offsets = "\n".join(f"    let d{i} = ({x} as i64) - ({c});" for i, (x, c) in enumerate(zip(names, self.center)))
        code.append(f"""pub fn cost({inputs}) -> i32 {{
{offsets}
    let total = {self.total};
    let low = if total < 0 {{ 0 }} else {{ total }};
    let kept = if low > 1073741823 {{ 1073741823 }} else {{ low }};
    (kept + ({self.floor})) as i32
}}
""")
        spec.append(f"""pub fn cost({inputs}) -> i32 ensures result >= {self.floor};
example cost({', '.join(map(str, self.center))}) admits {self.floor};
example cost({', '.join(['0'] * self.d)}) forbids {self.floor - 1};
""")
        os.makedirs(os.path.join(root, "src"))
        for name, text in {"Kamotsu.toml": MANIFEST, "src/model.mkt": "\n".join(code), "src/model.spec.mkt": "\n".join(spec)}.items():
            with open(os.path.join(root, name), "w") as f:
                f.write(text)


MANIFEST = """[package]
name = "fitted"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["model"]
"""


def kamotsu(binary, root, cache, *args):
    done = subprocess.run([binary, "--message-format", "json", "--package", root, "learn", "--item", "model::cost", *args],
                          capture_output=True, text=True, env={**os.environ, "KAMOTSU_EVIDENCE_CACHE": cache})
    records = [json.loads(line) for line in done.stdout.splitlines() if line.startswith("{")]
    return done, next((r["report"] for r in records if r["kind"] == "learn"), None)


def trial(binary, which, tolerance, family, d, case):
    f = Objective(family, d, case, which)
    start = f.cost([0] * d)
    targets = dict(zip(LEVELS, (f.floor + (start - f.floor) // 100, f.floor)))
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        root, cache = os.path.join(tmp, "package"), os.path.join(tmp, "cache")
        os.makedirs(cache)
        f.write(root)

        def search(root, level, name, model, rows, *args):
            hits = [i + 1 for i, x in enumerate(rows) if f.cost(x) <= targets[level]]
            row = {"family": family, "dimensions": d, "case": case, "level": level, "search": name, "model": model,
                   "training": len(rows), "training_hit": hits[0] if hits else "", "calls": "", "hit": ""}
            if root is not None:
                done, report = kamotsu(binary, root, cache, "--minimize", "--probes", str(BUDGET), "--at-most", str(targets[level]), *args)
                if done.returncode not in (0, 1) or report is None:
                    raise RuntimeError(f"{family} {d} {case} {name}:\n{done.stdout[-1500:]}{done.stderr[-1500:]}")
                for o in report["model"]["observations"]:
                    assert int(o["value"]) == f.cost([int(x) for x in o["input"]]) >= f.floor
                assert (done.returncode == 0) == report["target_met"]
                row.update(calls=report["evaluations"], hit=report["evaluations"] if report["target_met"] else "")
            out.append(row)

        for level in LEVELS:
            search(root, level, "default", "", [])
            search(root, level, "exact", "", [], "--save", os.path.join(tmp, f"{level}.json"))
        rng = random.Random(f"rows {which} {family} {d} {case}")
        for size in SIZES:
            rows = []
            while len(rows) < size:
                row = [rng.randint(-32768, 32767) for _ in range(d)]
                if row not in rows:
                    rows.append(row)
            inputs, copy = os.path.join(tmp, f"{size}.json"), os.path.join(tmp, f"fitted-{size}")
            with open(inputs, "w") as file:
                json.dump(rows, file)
            limit = max(1, int((start - f.floor) * tolerance))
            done, _ = kamotsu(binary, root, cache, "--max-error", str(limit), "--inputs", inputs, "--selection", "static", "--out", copy)
            fitted = done.returncode == 0
            model = "none"
            if fitted:
                with open(os.path.join(copy, "learn.json")) as file:
                    model = json.load(file)["model"]["family"]
            for level in LEVELS:
                search(copy if fitted else None, level, f"fitted-{size}", model, rows, "--guide", "model::cost_learned")
    return out


def measure(options):
    binary = os.path.abspath(options.kamotsu)
    work = [(family, d, case) for family in options.families.split(",") for d in (1, 2, 3)
            if d > 1 or family not in PAIRED for case in range(options.cases)]
    writer = csv.DictWriter(sys.stdout, FIELDS)
    writer.writeheader()
    with ThreadPoolExecutor(options.jobs) as pool:
        for rows in pool.map(lambda key: trial(binary, options.set, options.tolerance, *key), work):
            writer.writerows(rows)
            sys.stdout.flush()


MISS = float("inf")


def summary(path):
    opener = gzip.open if str(path).endswith(".gz") else open
    with opener(path, "rt") as f:
        rows = list(csv.DictReader(f))
    runs = {(r["family"], int(r["dimensions"]), int(r["case"]), r["level"], r["search"]): r for r in rows}
    number = lambda text: int(text) if text else MISS
    instances = sorted({k[:3] for k in runs}, key=lambda k: (FAMILIES.index(k[0]), *k[1:]))

    def calls(key, level, name):
        alone = number(runs[*key, level, "exact"]["hit"])
        if name in ("default", "exact"):
            return number(runs[*key, level, name]["hit"])
        size, paid = name.split("+")
        r = runs[*key, level, f"fitted-{size}"]
        # Without a fitted guide, search without one.
        after = alone if r["model"] == "none" else number(r["hit"])
        if not paid:
            return after
        total = min(number(r["training_hit"]), int(r["training"]) + after)
        return total if total <= BUDGET else MISS

    def cell(values):
        values = sorted(values)
        middle = values[(len(values) - 1) // 2]
        return f"{100 * sum(v < MISS for v in values) / len(values):.0f}%, {'>' if middle == MISS else middle}"

    names = ["default", "exact", *(f"{s}+{p}" for s in SIZES for p in ("", "training"))]
    titles = ["Default", "Exact", *(f"{s} rows{p}" for s in SIZES for p in (", search only", ", with training"))]
    for level in LEVELS:
        print(f"\nThreshold: {'99% of the way to the minimum' if level == '99%' else 'the exact minimum'}. Success rate and median calls.\n")
        print("| Family | Runs | " + " | ".join(titles) + " | Guides fitted |")
        print("| --- | ---: " + "| ---: " * (len(titles) + 1) + "|")
        for family in [*FAMILIES, None]:
            keys = [k for k in instances if family in (None, k[0])]
            if not keys:
                continue
            fitted = [sum(runs[*k, level, f"fitted-{s}"]["model"] != "none" for k in keys) for s in SIZES]
            cells = [cell([calls(k, level, name) for k in keys]) for name in names]
            print(f"| {family or 'all'} | {len(keys)} | " + " | ".join(cells) + f" | {', '.join(map(str, fitted))} |")
    print("\nPaired with the exact search on the same instance: fewer / equal / more calls\n")
    print("| Family | Threshold | " + " | ".join(titles[2:]) + " |\n| --- | --- " + "| ---: " * 4 + "|")
    for family in [*FAMILIES, None]:
        keys = [k for k in instances if family in (None, k[0])]
        for level in LEVELS if keys else ():
            cells = []
            for name in names[2:]:
                pairs = [(calls(k, level, name), calls(k, level, "exact")) for k in keys]
                cells.append(" / ".join(str(sum(p)) for p in ([a < b for a, b in pairs], [a == b for a, b in pairs], [a > b for a, b in pairs])))
            print(f"| {family or 'all'} | {level} | " + " | ".join(cells) + " |")
    kinds = defaultdict(int)
    for r in rows:
        if r["level"] == "exact" and r["search"].startswith("fitted"):
            kinds[r["search"], r["model"]] += 1
    print("\nFitted models: " + ", ".join(f"{s} {m} {n}" for (s, m), n in sorted(kinds.items())))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("kamotsu", nargs="?")
    parser.add_argument("--summary", nargs="?", const=ARCHIVE)
    parser.add_argument("--set", choices=("tune", "holdout"), default="holdout")
    parser.add_argument("--tolerance", type=float, default=0.05)
    parser.add_argument("--families", default=",".join(FAMILIES))
    parser.add_argument("--cases", type=int, default=8)
    parser.add_argument("--jobs", type=int, default=8)
    options = parser.parse_args()
    if options.summary:
        summary(options.summary)
    elif options.kamotsu:
        measure(options)
    else:
        parser.error("name a kamotsu binary or --summary")


main()
