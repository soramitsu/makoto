#!/usr/bin/env python3
"""Direct paired comparison of the count-first and grouped Makoto batches.

The unmodified mixes.rs trial format calls the first arm M and the second R.
Here M runs count-first and R runs grouped. The Rust receipt sums remain the
independent oracle. Each link order gets all 120 pairs for every distribution.
"""
import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import struct
import subprocess

import mixes
import paired_stats
import driver
import wrapper


SAMPLES = 120
ORDERS = ("count-first", "grouped-first")
MIX_SOURCE = "558543d5244f7b1804a7f2ad04bbc61366b630e91acc33246a056436497edb9d"
GROUPED_OBJ = "46eefc8fda6a8aac184dc35d7412f54e31726fa166a70553ffac28d17747e93f"
LOOPS = {
    "count": "2380ac38f29bfa1d6f9939f78beffde3e7c5193a3826614e8c437a542f38615b",
    "grouped": "9b51d9c7f47328d5730169e674c74cc6dab53dcb0cf41eb751ef47a09aa84d24",
}
SYMBOL = mixes.arm.SYMBOL[1:]
EXPORTS = ("record_one", "record_batch", "report_period", "close_period", "lifetime_valid",
           "maintenance_window_ok", "payment_window_ok")
require, digest = mixes.require, mixes.digest


def binding(text):
    """Clone just the declaration and two wrappers, sharing all types and guards."""
    require(sha256(text.encode()).hexdigest() == mixes.SOURCES["selfcheck.rs"], "unrecognized binding")
    decl = next(line for line in text.splitlines() if f"pub fn {SYMBOL}(" in line)
    text = text.replace(decl, decl + "\n" + decl.replace(SYMBOL, "grouped_" + SYMBOL))
    for old, new in [("record_raw", "grouped_raw"), ("record_batch", "grouped_batch")]:
        start = text.index("    pub fn " + old + "(")
        end = text.index("\n    }", start) + len("\n    }")
        extra = text[start:end].replace("pub fn " + old, "pub fn " + new)
        extra = extra.replace("record_raw(", "grouped_raw(").replace(SYMBOL, "grouped_" + SYMBOL)
        text = text[:end] + "\n" + extra + text[end:]
    # Inline the Sums conversion so both timed arms make the same FFI call sequence.
    return text.replace("fn ref_record(", "fn rust_record(") + """
#[inline(always)]
fn ref_record(t: &mut Sums, c: &ffi::Columns, lo: usize, hi: usize) -> (usize, u8) {
    let mut native = mk_totals(t);
    let got = ffi::grouped_batch(&mut native, c, lo, hi);
    *t = mk_sums(&native);
    (got.accepted as usize, got.code)
}
"""


def commands(order):
    require(order in ORDERS, "unknown object order")
    cc, rust = mixes.compile_commands(True)
    symbols = [SYMBOL.removesuffix("record_batch") + name for name in EXPORTS]
    defines = [f"-D{s}=grouped_{s}" for s in symbols]
    second = [*cc[:cc.index("-c")], *defines, "-c", "grouped.c", "-o", "grouped.o"]
    at = rust.index("link-arg=kernel.o") + (1 if order == ORDERS[0] else -1)
    rust[at:at] = ["-C", "link-arg=grouped.o"]
    return [cc, second, rust]


def inputs(root):
    count, grouped = root / "count-run", root / "grouped-run"
    fixtures = [mixes.count_fixture(count), mixes.grouped_fixture(grouped)]
    bodies = [mixes.check_inputs(p, f) for p, f in zip((count, grouped), fixtures)]
    programs = {
        "kernel.c": (count / "kernel.c").read_bytes(),
        "grouped.c": (grouped / "kernel.c").read_bytes(),
        "main.rs": (mixes.HERE / "mixes.rs").read_bytes(),
        "selfcheck.rs": binding((count / "selfcheck.rs").read_text()).encode(),
        **{name: (count / name).read_bytes() for name in ("timing.rs", "oracles.rs")},
    }
    require(sha256(programs["main.rs"]).hexdigest() == MIX_SOURCE, "changed trial driver")
    a, b = [json.loads((p / "manifest.json").read_bytes()) for p in (count, grouped)]
    require(a["versions"] == b["versions"] and a["platform"] == b["platform"],
            "different primary tools or platform")
    return programs, bodies, fixtures, a


def links(path, order, bodies):
    """Check the linked kernels, both call adapters and matching timed loops."""
    image = mixes.arm.Image(path)
    addresses, trace, records = [], [], {}
    for name, symbol, adapter, flag, expected in [
        ("count", "_" + SYMBOL, wrapper.WRAPPER, 1, bodies[0]),
        ("grouped", "_grouped_" + SYMBOL, "_4main6corpus3ffi13grouped_batch", 0, bodies[1]),
    ]:
        target, raw = image.symbol(symbol)
        require(raw == expected and image.function(target) == (symbol, raw), "changed " + name)
        addresses.append(target)
        entry, binding_bytes = driver.unique(image, adapter)
        wrapper.project(entry, target, binding_bytes)
        start, loop = driver.unique(image, f"_4main6corpus5batchKb{flag}_EB4_")
        require(sha256(loop).hexdigest() == LOOPS[name], "changed " + name + " timing loop")
        for base, data in [(target, raw), (entry, binding_bytes), (start, loop)]:
            require(not any(base - 8 < p < base + len(data) for p in image.patches),
                    "runtime fixup inside measured instructions")
        words = [word for word, in struct.iter_unpack("<I", loop)]
        calls = {i: start + 4 * (i + mixes.arm.signed(word & 0x3ffffff, 26))
                 for i, word in enumerate(words) if word >> 26 == 0x25}
        require(len(words) == 112 and list(calls) == [34, 79, 103]
                and calls[34] == calls[79] == entry, "different timed call targets")
        # Compare all ordinary words, replacing PC-relative calls with their
        # roles. Both loops must use the same final shared helper address.
        words[34] = words[79] = "adapter"
        words[103] = calls[103]
        trace.append(words)
        records[name] = {
            "address": hex(target), "batch": sha256(raw).hexdigest(),
            "adapter": sha256(binding_bytes).hexdigest(), "loop": sha256(loop).hexdigest(),
        }
    require(trace[0] == trace[1], "different timed arm instructions")
    require((addresses[0] < addresses[1]) == (order == ORDERS[0]), "wrong object order")
    return records


def manifest(folder, order, source, host):
    programs, bodies, fixtures, meta = source
    for name, raw in programs.items():
        require((folder / name).read_bytes() == raw, "changed source " + name)
    require(digest(folder / "kernel.o") == fixtures[0].obj and
            digest(folder / "grouped.o") == GROUPED_OBJ, "different compiled objects")
    names = [*programs, "kernel.o", "grouped.o", "measure", "trials.csv", "prefixes.csv",
             "measurement.log"]
    return {
        "order": order, "samples": SAMPLES, "arms": {"M": "count", "R": "grouped"},
        "commands": commands(order), "versions": meta["versions"], "platform": meta["platform"],
        "primary_images": [f.image for f in fixtures], "host": host,
        "links": links(folder / "measure", order, bodies),
        "files": {name: digest(folder / name) for name in names},
    }


def measure(root, out):
    source = inputs(root)
    programs, bodies, fixtures, meta = source
    require(platform.system() == "Darwin" and platform.machine() == "arm64"
            and platform.platform() == meta["platform"], "need matching Apple ARM64 host")
    versions = {c[0]: subprocess.check_output([c[0], "--version"], text=True).strip()
                for c in mixes.compile_commands(True)}
    require(versions == meta["versions"], "different compiler versions")
    cpu = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
    out.mkdir()
    for order in ORDERS:
        folder = out / order
        folder.mkdir()
        for name, raw in programs.items():
            (folder / name).write_bytes(raw)
        for command in commands(order):
            subprocess.run(command, cwd=folder, check=True)
        links(folder / "measure", order, bodies)
        require(digest(folder / "kernel.o") == fixtures[0].obj and
                digest(folder / "grouped.o") == GROUPED_OBJ, "different compiled objects")
        image = digest(folder / "measure")
        before = os.getloadavg()
        with (folder / "measurement.log").open("xb") as log:
            subprocess.run(["./measure", str(SAMPLES)], cwd=folder, check=True, stdout=log)
        host = {"cpu": cpu, "before": before, "after": os.getloadavg()}
        require(digest(folder / "measure") == image, "executable changed during measurement")
        mixes.summarize(folder, SAMPLES)
        mixes.write(folder / "manifest.json", manifest(folder, order, source, host))


def statistics(folder, *, seen=None):
    # The original reader validates the pinned 112 snapshots and run log.
    # Preserve the CSV as written, then label both Makoto arms explicitly.
    rows = mixes.summarize(folder, SAMPLES, seen=seen)
    details = paired_stats.analyze(folder / "trials.csv", SAMPLES)
    slow = {name: dict(count=0, grouped=0, both=0, either=0) for name in mixes.MIXES}
    with (folder / "trials.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            c = int(row["makoto_ns"]) > 2 * int(row["makoto_cpu_ns"])
            g = int(row["rust_ns"]) > 2 * int(row["rust_cpu_ns"])
            item = slow[row["mix"]]
            item["count"] += c
            item["grouped"] += g
            item["both"] += c and g
            item["either"] += c or g
    result = {}
    for name, data in rows.items():
        require(details[name]["over_twice_cpu"] == slow[name]["either"], "delay count mismatch")
        record = {"over_twice_cpu": slow[name]}
        for clock in ("wall", "cpu"):
            raw, paired = data[clock], details[name][clock]
            record[clock] = {
                "count_ns_per_row": raw["makoto_ns_per_row"],
                "grouped_ns_per_row": raw["rust_ns_per_row"],
                "count_wins": raw["wins"], "ties": raw["ties"],
                "grouped_wins": SAMPLES - raw["wins"] - raw["ties"],
                "grouped_over_count": paired["pooled"], "balanced": paired["balanced"],
                "interval95": paired["interval95"], "count_first": paired["makoto_first"],
                "grouped_first": paired["rust_first"],
            }
        result[name] = record
    return result, mixes.slower_profiles(rows, SAMPLES)


def check(root, out):
    source = inputs(root)
    seen, cpus, runs, missed = set(), set(), {}, []
    blocks = set()
    for order in ORDERS:
        folder = out / order
        path = folder / "manifest.json"
        host = json.loads(path.read_bytes())["host"]
        index = manifest(folder, order, source, host)
        require(path.read_bytes() == (json.dumps(index, indent=2) + "\n").encode(),
                "changed direct comparison inputs or outputs")
        raw = index["files"]["trials.csv"]
        require(raw not in seen, "repeated trial stream")
        seen.add(raw)
        cpus.add(host["cpu"])
        data, losses = statistics(folder, seen=blocks)
        runs[order] = {"manifest": digest(path), "trials": raw, "mixes": data,
                       "load": [host["before"][0], host["after"][0]]}
        missed.extend(f"{order}/{mix}" for mix in losses)
    require(len(cpus) == 1, "different hosts")
    return {"cpu": cpus.pop(), "samples": SAMPLES, "pairs": SAMPLES * len(ORDERS) * len(mixes.MIXES),
            "runs": runs, "missed": missed, "faster": not missed}


def markdown(report):
    lines = [
        "# Count versus grouped on identical inputs",
        "",
        f"{report['cpu']} · {report['pairs']:,} pairs · {SAMPLES} pairs per distribution "
        "and link order",
        "",
        "Both arms run Makoto. C is the count variant and G the earlier grouped variant.",
        "The raw driver uses M for C and R for G, including its legacy CSV column names.",
        "Rust computes expected totals outside the timed sections. All 112 reference",
        "snapshots matched in each build. Each trial processes a million rows in 16",
        "independent slices using the same synthetic ledger as its paired trial.",
        "Both links reproduced the two archived batch functions byte for byte.",
        "Both 77-instruction adapters matched their templates, and the two timed",
        "loops differed only at the three relative calls.",
        "",
        "The first object in the linker command changes between builds. In both builds",
        "the run order cycles through CG, GC, GC, CG. Speedups are median paired",
        "grouped time divided by count time. **Above one favors count.** Wins are",
        "strict. The delay column counts trials where elapsed time exceeded twice",
        "thread CPU time for C, G, or either arm. It cannot identify the cause.",
        "All trials contribute to the result.",
        "",
        "| Input | Linked first | Elapsed | C wins | CPU | C wins | Delayed C / G / either |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    order_rows = []
    for name in mixes.MIXES:
        for order in ORDERS:
            row = report["runs"][order]["mixes"][name]
            wall, cpu, slow = row["wall"], row["cpu"], row["over_twice_cpu"]
            label = order.removesuffix("-first")
            lines.append(f"| {name} | {label} | {wall['grouped_over_count']:.4f}× "
                         f"| {wall['count_wins']} | {cpu['grouped_over_count']:.4f}× "
                         f"| {cpu['count_wins']} | {slow['count']} / {slow['grouped']} / "
                         f"{slow['either']} |")
            order_rows.append(f"| {name} | {label} | {wall['count_first']:.4f} "
                              f"| {wall['grouped_first']:.4f} | {wall['balanced']:.4f} "
                              f"| {cpu['balanced']:.4f} |")
    lines.append("")
    for order in ORDERS:
        start, end = report["runs"][order]["load"]
        lines.append(f"- The {order} build began at a one-minute load average of "
                     f"{start:.1f} and finished at {end:.1f}.")
    lines.extend([
        "",
        "## Execution order",
        "",
        "CG and GC split elapsed speedups by which arm ran earlier in the pair.",
        "The balanced estimates give equal weight to the median log speedup in",
        "each position of the cycle. The JSON intervals assume independent,",
        "stable repetitions within each position. Load changes can violate this.",
        "",
        "| Input | Linked first | CG | GC | Balanced elapsed | Balanced CPU |",
        "| --- | --- | ---: | ---: | ---: | ---: |",
        *order_rows,
        "",
        "## Comparisons that missed the elapsed gate",
        "",
        "Count needs a favorable median and a strict majority of wins for each",
        "distribution in both builds. These direct comparisons isolate the two",
        "Makoto builds on this host and have no Rust speed threshold.",
        "",
    ])
    lines.extend(["- " + label for label in report["missed"]] or ["All comparisons passed."])
    return "\n".join(lines) + "\n"


def save(root, out):
    result = check(root, out)
    with (out / "report.json").open("x") as f:
        print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False), file=f)
    with (out / "report.md").open("x") as f:
        f.write(markdown(result))
    return replay(root, out)


def replay(root, out=None):
    """Recheck inputs, linked code, raw clocks and reports as data only."""
    out = out or root / "paired"
    result = check(root, out)
    encoded = json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n"
    require((out / "report.json").read_bytes() == encoded.encode(), "changed paired summary")
    require((out / "report.md").read_bytes() == markdown(result).encode(), "changed paired table")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="directory containing count-run and grouped-run")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="build and run in a new directory on Apple ARM64")
    mode.add_argument("--replay", type=Path, help="recheck a retained direct comparison")
    parser.add_argument("--markdown", action="store_true")
    parser.add_argument("--require-faster", action="store_true", help="exit 2 on any elapsed miss")
    args = parser.parse_args()
    if args.out:
        measure(args.root, args.out)
        summary = save(args.root, args.out)
    else:
        summary = replay(args.root, args.replay)
    if args.markdown:
        print(markdown(summary), end="")
    else:
        print(json.dumps(summary, indent=2, sort_keys=True, allow_nan=False))
    if args.require_faster and not summary["faster"]:
        raise SystemExit(2)
