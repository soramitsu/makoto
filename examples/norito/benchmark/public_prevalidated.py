"""Measure the loaded public Norito writer against the independent Makoto encoder on prevalidated owned strings."""

import argparse
import csv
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
from public_string_abi import ENTRIES, entry_indices, sha, write_json, writer_entries
from strict_scalar import FLAGS, SANITIZE, SEED, TOOLCHAIN, bind, bind_clocks, bind_observe, reference_source

DEFAULT_LENGTHS = (0, 8, 32, 118, 119, 120, 127, 128, 256, 1024, 4096, 16384, 65535)


def build_driver(stage, seed, *, ids=None, placement=None, check=False):
    """Compile the shared Makoto workload, varying only the loaded ABI and retained storage."""
    seed = seed.resolve(strict=True)
    framed = subprocess.check_output([
        "sh", TOOLCHAIN / "maintainer/reference-input.sh", HERE / "prevalidated.mkt", stage / "src",
        "bytes", "decimal", "little_endian", "utf8", "leb128", "--",
        "hooks", "timing", "typed_api", "typed_corpus", "typed_reference",
    ])
    identity = {"kind": "makoto", "seed_sha256": sha(seed.read_bytes()),
                "driver_input_sha256": sha(framed), "crc_source_sha256": sha((HERE / "crc_reference.mkt").read_bytes())}
    program = bind_observe(bind_clocks(subprocess.check_output([seed], input=framed).decode()))
    program = bind(program, "reference_crc", r"m_u64 @\(m_slice v_data\)", """
    extern uint64_t reference_crc(const uint8_t *, size_t);
    return reference_crc(v_data.data, v_data.len);
""")
    program = bind(program, "prepare", r"m_bool @\(m_usize v_slot, m_slice v_input\)", """
    extern _Bool prepare_text(size_t, const uint8_t *, size_t);
    return prepare_text(v_slot, v_input.data, v_input.len);
""")
    program = bind(program, "release", r"void @\(m_usize v_slot\)", """
    extern void release_text(size_t);
    release_text(v_slot);
""")
    signature = r"m_usize @\(m_bytes v_out, m_slice v_schema, m_usize v_slot"
    for name, tail, alignment in [("encode_prepared", r"\)", "8"), ("encode_aligned", r", m_usize v_alignment\)", "v_alignment")]:
        program = bind(program, name, signature + tail, f"""
    extern size_t encode_text(uint8_t *, size_t, const uint8_t *, size_t, size_t);
    check(v_schema.len == 16);
    return encode_text(v_out.data, v_out.len, v_schema.data, v_slot, {alignment});
""")
    flags = [*FLAGS, "-mcpu=native"]
    if check:
        flags.extend(SANITIZE)
    if ids is None:
        adapter = HERE / "fixed_abi.c"
        exe = stage / "fixed-prevalidated"
    else:
        adapter = CONFORMANCE / "writer_abi.c"
        exe = stage / "public-prevalidated"
        flags.extend(["-DBENCHMARK", writer_entries(ids)])
        if placement == "individual":
            flags.append("-DINDIVIDUAL")
    (stage / "driver.input").write_bytes(framed)
    (stage / "driver.c").write_text(program)
    (stage / "reference.c").write_text(reference_source(seed))
    for path in (adapter, HERE / "clock.c", HERE / "crc_reference.mkt"):
        (stage / path.name).write_bytes(path.read_bytes())
    if (sha((stage / "crc_reference.mkt").read_bytes()) != identity["crc_source_sha256"]
            or sha(seed.read_bytes()) != identity["seed_sha256"]):
        raise ValueError("reference or seed changed while building")
    subprocess.run(["cc", *flags, "driver.c", "reference.c", "clock.c", adapter.name, "-o", exe],
                   cwd=stage, check=True)
    return exe, identity


def timing_reference(fields):
    for name in ("rust", "reference"):
        columns = ["process", "pair", name + "_first", "bytes", "corpus", "frame_length",
                   "output_capacity", "operations", name + "_cpu_ns", "makoto_cpu_ns",
                   name + "_wall_ns", "makoto_wall_ns", "guard_sum"]
        if list(fields) == columns:
            return name
    raise ValueError("unrecognized timing header")


def summarize_processes(paths, reference=None):
    """Summarize paired raw public-writer CSVs, verifying complete, balanced process inventories."""
    by_case = {}
    expected = None
    process_ids = set()
    for path in paths:
        with Path(path).open(newline="") as stream:
            reader = csv.DictReader(stream)
            variant = timing_reference(reader.fieldnames or ())
            if reference is not None and variant != reference:
                raise ValueError("mixed timing references")
            reference = variant
            rows = list(reader)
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
            other = [float(row[f"{reference}_{clock}_ns"]) for row in rows]
            makoto = [float(row[f"makoto_{clock}_ns"]) for row in rows]
            if not all(x > 0 and math.isfinite(x) for x in other + makoto):
                raise ValueError("invalid timing observation")
            ratios = [r / m for r, m in zip(other, makoto)]
            clocks[clock] = {
                f"{reference}_ns": median(other), "makoto_ns": median(makoto), "paired_speedup": median(ratios),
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
    for key in ("image", "core", "build", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--seed", type=Path, default=SEED)
    parser.add_argument("--check", action="store_true", help="instrument the caller with ASan and UBSan")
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
    inputs = {key: getattr(args, key).read_bytes() for key in ("image", "core", "build")}
    build = json.loads(inputs["build"])
    ids = entry_indices(inputs["core"], build)
    if sha(inputs["image"]) != build["image_sha256"]:
        raise ValueError("loadable image differs from the native build receipt")
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out) as tmp:
        stage = Path(tmp).resolve()
        image = stage / "library.dylib"
        image.write_bytes(inputs["image"])
        exe, reference = build_driver(stage, args.seed, ids=ids, placement=args.placement, check=args.check)
        outputs = []
        samples = []
        for process in range(args.processes):
            raw = stage / f"process-{process}.csv"
            load = os.getloadavg()
            with raw.open("w") as fd:
                subprocess.run([exe, str(process), str(args.pairs), *map(str, args.lengths)],
                               cwd=stage, stdout=fd, check=True)
            digest = sha(raw.read_bytes())
            filename = f"process-{process}-{digest}.csv"
            outputs.append((raw, filename))
            samples.append({"filename": filename, "sha256": digest, "start_load_average": load,
                            "finish_load_average": os.getloadavg()})
        if sha(image.read_bytes()) != build["image_sha256"]:
            raise ValueError("image changed during benchmarking")
        cases = summarize_processes([raw for raw, _ in outputs], "reference")
        if set(cases) != {f"{n}:{c}" for n in args.lengths for c in ("ASCII", "multilingual")} or any(
            row["cpu"]["pairs"] != args.processes * args.pairs for row in cases.values()
        ):
            raise ValueError("incomplete requested corpus or timing samples")
        for raw, filename in outputs:
            raw.replace(args.out / filename)
        sources = (HERE / "prevalidated.mkt", Path(__file__), stage / "clock.c", stage / "writer_abi.c",
                   CONFORMANCE / "public_string_abi.py", HERE / "strict_scalar.py", stage / "reference.c", stage / "driver.c")
        write_json(args.out / "report.json", {
            "image_sha256": build["image_sha256"], "canonical_core": build["canonical_core"],
            "core_entries": dict(zip(ENTRIES, ids)), "native_build_receipt_sha256": sha(inputs["build"]),
            "makoto_reference": reference, "sanitized": args.check,
            "driver_inputs_sha256": {f.name: sha(f.read_bytes()) for f in sources}, "executable_sha256": sha(exe.read_bytes()),
            "method": "Separate public start, write_text, seal calls. Compact layout, alignment 8. Both writers reuse owned validated input and equal-capacity output. One user-initiated thread alternates timing order. Paired reference/client ratios above 1 favor Makoto.",
            "text_placement": args.placement, "processes": args.processes, "pairs_per_process": args.pairs,
            "samples": samples, "cases": cases,
        })
    wins = sum(v["cpu"]["paired_speedup"] > 1 for v in cases.values())
    print(f"The public writer used less thread CPU time in {wins} of {len(cases)} cases by median paired ratio.")


if __name__ == "__main__":
    main()
