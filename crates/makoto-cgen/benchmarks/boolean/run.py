"""Time the same Makoto sources with two release compilers and one C toolchain."""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
FLAGS = ["-std=c11", "-O3"]
SIZE = 224


def build(compiler, cc, name, directory):
    package = directory / name
    (package / "src").mkdir(parents=True)
    (package / "src/main.mkt").write_bytes((HERE / f"{name}.mkt").read_bytes())
    toolchain = ('makoto = "0.2.0"\nproof_profile = "makoto-linear/4"'
                 if name == "wide" else 'makoto = "0.1.0"')
    (package / "Kamotsu.toml").write_text(f"""[package]
name = "{name}"
version = "0.1.0"
edition = "2027"

[toolchain]
{toolchain}

[capabilities]
io = true
""")
    c = directory / f"{name}.c"
    binary = directory / f"{name}.bin"
    with c.open("wb") as out:
        subprocess.run([compiler, "emit-c", "--release", package], stdout=out, check=True)
    subprocess.run([cc, *FLAGS, c, "-o", binary], check=True)
    return binary


def measure(binaries, rounds):
    samples = [[], []]
    # Warm up both binaries. Vary the seed and alternate which build runs first.
    for i in range(rounds + 1):
        data = bytes([(65 + 73 * i) % 256, SIZE])
        results = []
        for j in (i % 2, 1 - i % 2):
            start = time.perf_counter_ns()
            result = subprocess.run([binaries[j]], input=data, stdout=subprocess.PIPE, check=True)
            elapsed = time.perf_counter_ns() - start
            results.append(result.stdout)
            if i:
                samples[j].append(elapsed / 1e6)
        if not results[0].strip() or results[0] != results[1]:
            raise RuntimeError(f"checksum mismatch for {data!r}: {results!r}")
    before, after = map(statistics.median, samples)
    return dict(baseline_ms=before, candidate_ms=after, speedup=before / after,
                baseline_samples_ms=samples[0], candidate_samples_ms=samples[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--rounds", default=20, type=int)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("need at least one measured round")
    report = {"cc": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
              "flags": FLAGS, "rounds": args.rounds}
    with tempfile.TemporaryDirectory() as root:
        for name in ("product", "masks", "wide", "map"):
            binaries = [build(path.resolve(), args.cc, name, Path(root) / str(i))
                        for i, path in enumerate((args.baseline, args.candidate))]
            report[name] = measure(binaries, args.rounds)
            report[name]["iterations"] = SIZE * 2 * 65535 if name == "map" else SIZE * 131072 + 1
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
