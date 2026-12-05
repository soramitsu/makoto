"""Measure the loaded public Norito writer against Rust to_bytes_in on prevalidated owned strings."""

import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CONFORMANCE = HERE.parent / "conformance"
sys.path.insert(0, str(CONFORMANCE))
from public_string_abi import ENTRIES, entry_indices, sha, write_json

DEFAULT_LENGTHS = (0, 8, 32, 118, 119, 120, 127, 128, 256, 1024, 4096, 16384, 65535)


def summarize_processes(paths):
    """Summarize paired raw public-writer CSVs, verifying complete, balanced process inventories."""
    by_case = {}
    expected = None
    process_ids = set()
    for path in paths:
        with Path(path).open(newline="") as stream:
            rows = list(csv.DictReader(stream))
        ids = {int(row["process"]) for row in rows}
        if len(ids) != 1 or ids & process_ids:
            raise ValueError("expected one fresh process per CSV")
        process_ids.update(ids)
        seen = set()
        for row in rows:
            key = (int(row["bytes"]), row["corpus"])
            pair = int(row["pair"])
            if (*key, pair) in seen or pair < 0:
                raise ValueError("invalid or duplicate timing pair")
            seen.add((*key, pair))
            by_case.setdefault(key, []).append(row)
        if expected is None:
            pair_numbers = {pair for _, _, pair in seen}
            cases = {(n, corpus) for n, corpus, _ in seen}
            if pair_numbers != set(range(len(pair_numbers))) or len(seen) != len(cases) * len(pair_numbers):
                raise ValueError("incomplete per-case sample sequence")
            expected = seen
        elif expected != seen:
            raise ValueError("processes have different timing inventories")
    if not by_case:
        raise ValueError("no timing observations")
    result = {}
    for (size, corpus), rows in sorted(by_case.items()):
        clocks = {}
        for clock in ("cpu", "wall"):
            rust = [float(row[f"rust_{clock}_ns"]) for row in rows]
            makoto = [float(row[f"makoto_{clock}_ns"]) for row in rows]
            if not all(x > 0 and math.isfinite(x) for x in rust + makoto):
                raise ValueError("invalid timing observation")
            ratios = [r / m for r, m in zip(rust, makoto)]
            clocks[clock] = {
                "rust_ns": median(rust), "makoto_ns": median(makoto), "paired_speedup": median(ratios),
                "pair_wins": sum(r > 1 for r in ratios), "pair_ties": sum(r == 1 for r in ratios),
                "pair_losses": sum(r < 1 for r in ratios), "pairs": len(rows),
                "process_median_speedups": [
                    median(v for v, row in zip(ratios, rows) if int(row["process"]) == pid)
                    for pid in sorted(process_ids)
                ],
            }
        result[f"{size}:{corpus}"] = clocks
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "build", "rust-reference", "iroha", "rlib", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--placement", choices=("contiguous", "individual"), default="contiguous")
    parser.add_argument("--lengths", nargs="+", type=int, default=DEFAULT_LENGTHS)
    parser.add_argument("--processes", type=int, default=5)
    parser.add_argument("--pairs", type=int, default=11)
    args = parser.parse_args()
    if sys.platform != "darwin" or platform.machine() != "arm64":
        parser.error("the public library ABI is Darwin ARM64")
    if args.processes < 1 or args.pairs < 1 or len(set(args.lengths)) != len(args.lengths) or any(
        n < 0 or n > 65535 for n in args.lengths
    ):
        parser.error("use positive process and pair counts and distinct lengths from 0 through 65535")
    inputs = {key: getattr(args, key).read_bytes() for key in ("image", "core", "build", "rust_reference")}
    build = json.loads(inputs["build"])
    reference = json.loads(inputs["rust_reference"])["rust_reference"]
    ids = entry_indices(inputs["core"], build)
    if sha(inputs["image"]) != build["image_sha256"]:
        raise ValueError("loadable image differs from the native build receipt")
    with args.rlib.open("rb") as fd:
        rlib_hash = hashlib.file_digest(fd, "sha256").hexdigest()
    rustc = subprocess.check_output(["rustc", "--version"], cwd=args.iroha, text=True).strip()
    if rlib_hash != reference["rlib_sha256"] or rustc != "rustc " + reference["rustc"]:
        raise ValueError("Rust rlib or compiler differs from the benchmark reference")
    deps = args.rlib.resolve().parent
    if deps.name != "deps":
        deps /= "deps"
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out) as tmp:
        stage = Path(tmp).resolve()
        image = stage / "library.dylib"
        image.write_bytes(inputs["image"])
        clock = stage / "clock.o"
        exe = stage / "public-prevalidated"
        driver = HERE / "public_prevalidated.rs"
        subprocess.run(["cc", "-O2", "-c", HERE / "clock.c", "-o", clock], check=True)
        subprocess.run(["rustc", "--edition=2024", "-C", "opt-level=3", "-C", "target-cpu=native",
                        driver, "--extern", f"norito={args.rlib.resolve()}", "-L", f"dependency={deps}",
                        "-C", f"link-arg={clock}", "-o", exe], cwd=args.iroha, check=True)
        outputs = []
        samples = []
        for process in range(args.processes):
            raw = stage / f"process-{process}.csv"
            load = os.getloadavg()
            with raw.open("w") as fd:
                subprocess.run([exe, image, *map(str, ids), str(process), str(args.pairs),
                                args.placement, ",".join(map(str, args.lengths))], stdout=fd, check=True)
            digest = sha(raw.read_bytes())
            filename = f"process-{process}-{digest}.csv"
            outputs.append((raw, filename))
            samples.append({"filename": filename, "sha256": digest, "start_load_average": load,
                            "finish_load_average": os.getloadavg()})
        cases = summarize_processes([raw for raw, _ in outputs])
        if set(cases) != {f"{n}:{c}" for n in args.lengths for c in ("ASCII", "multilingual")} or any(
            row["cpu"]["pairs"] != args.processes * args.pairs for row in cases.values()
        ):
            raise ValueError("incomplete requested corpus or timing samples")
        for raw, filename in outputs:
            raw.replace(args.out / filename)
        sources = (driver, Path(__file__), HERE / "clock.c", CONFORMANCE / "public_string_abi.rs",
                   CONFORMANCE / "public_string_abi.py")
        write_json(args.out / "report.json", {
            "image_sha256": build["image_sha256"], "canonical_core": build["canonical_core"],
            "core_entries": dict(zip(ENTRIES, ids)), "native_build_receipt_sha256": sha(inputs["build"]),
            "rust_reference": reference, "rust_reference_receipt_sha256": sha(inputs["rust_reference"]),
            "driver_inputs_sha256": {f.name: sha(f.read_bytes()) for f in sources}, "executable_sha256": sha(exe.read_bytes()),
            "method": "Separate public start, write_text, seal calls. Compact layout, alignment 8. Both writers reuse owned validated input and equal-capacity output. One user-initiated thread alternates timing order. Paired Rust/Makoto ratios above 1 favor Makoto.",
            "text_placement": args.placement, "processes": args.processes, "pairs_per_process": args.pairs,
            "samples": samples, "cases": cases,
        })
    wins = sum(v["cpu"]["paired_speedup"] > 1 for v in cases.values())
    print(f"Makoto won {wins} of {len(cases)} case medians on the thread CPU clock.")


if __name__ == "__main__":
    main()
