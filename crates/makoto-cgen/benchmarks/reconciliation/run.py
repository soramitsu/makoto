#!/usr/bin/env python3
"""Check and time the external fee reconciliation fixture on one million receipts."""

import argparse
import atexit
from functools import lru_cache
import hashlib
import json
import os
import platform
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
NAME = "niue_fee_reconciliation"


@lru_cache(maxsize=1)
def tools():
    """Keep the readers that native.sh builds for the time of this process."""
    work = tempfile.TemporaryDirectory(prefix="benchmark-readers-")
    atexit.register(work.cleanup)
    return work.name


def native(*args, data=b""):
    """Run one Makoto reader. The argument "-" stands for the given data."""
    env = dict(os.environ)
    env.setdefault("BENCHMARK_TOOLS", tools())
    result = subprocess.run(["sh", HERE / "native.sh", *args], input=data, capture_output=True, env=env)
    if result.returncode or not result.stdout:
        raise ValueError(result.stderr.decode().strip() or "invalid Core inputs")
    return result.stdout


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def check_timing(path, manifest, *, mutations=False):
    """Replay saved trials, including in-memory manifests during a run."""
    files = [path / name for name in ("trials.csv", "measurement.log")]
    for file in files:
        if not file.is_file() or file.is_symlink():
            raise ValueError(f"missing or indirect {file.name}")
    data = json.dumps(manifest, allow_nan=False).encode()
    flags = ["--mutations"] if mutations else []
    report = json.loads(native("replay", "-", *files, *flags, data=data))
    if not mutations:
        report["totals"] = tuple(report["totals"])
    return report


def compile_commands(thread_cpu):
    return [
        [
            "clang", "-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin",
            "-c", "kernel.c", "-o", "kernel.o",
        ],
        [
            "rustc", "--edition=2021", "--cfg", "inline_port",
            *(["--cfg", "thread_cpu"] if thread_cpu else []), "-C", "opt-level=3",
            "-C", "codegen-units=1", "-C", "lto=fat", "-C", "link-arg=kernel.o",
            "main.rs", "-o", "measure",
        ],
    ]


def archive(root, args, versions, measure):
    destination = args.archive
    destination.mkdir()
    for name in ("main.rs", "selfcheck.rs", "oracles.rs", "timing.rs", "kernel.c",
                 "kernel.o", "measure", "trials.csv"):
        shutil.copy2(root / name, destination / name)
    for name in ("src", "target/release"):
        shutil.copytree(root / "package" / name, destination / "package" / name)
    for name in ("Kamotsu.toml", "Kamotsu.lock"):
        shutil.copyfile(root / "package" / name, destination / "package" / name)
    (destination / "measurement.log").write_bytes(measure.stdout)

    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    manifest = {
        "format": 1,
        "platform": platform.platform(),
        "versions": versions,
        "tools": {name: digest(root / name) for name in ("kamotsu", "makotoc")},
        "commands": compile_commands(args.thread_cpu),
        "samples": args.samples,
        "thread_cpu": args.thread_cpu,
        "exit": measure.returncode,
        "files": {str(p.relative_to(destination)): digest(p)
                  for p in sorted(destination.rglob("*")) if p.is_file()},
    }
    index = json.dumps(manifest, sort_keys=True, indent=2) + "\n"
    (destination / "manifest.json").write_text(index, encoding="utf-8")
    print(f"{digest(destination / 'manifest.json')}  {destination / 'manifest.json'}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, help="reconciliation package with selfcheck/")
    parser.add_argument("--tools", type=Path, default=Path("target/release"))
    parser.add_argument("--samples", type=int, default=60)
    parser.add_argument(
        "--archive", type=Path,
        help="retain the exact linked binary, sources, release, raw trials and digests in a new directory",
    )
    parser.add_argument(
        "--trials-csv", type=Path,
        help="save execution order and elapsed nanoseconds for every measured trial to a new file",
    )
    parser.add_argument(
        "--thread-cpu", action="store_true",
        help="also measure thread CPU time on macOS or Linux and append it to each CSV row",
    )
    parser.add_argument(
        "--services", action="store_true",
        help="select Makoto 0.2.0 and makoto-linear/4 on the temporary copy",
    )
    parser.add_argument(
        "--mutations", action="store_true",
        help="also run the fixture's rejection/mutants.py after timing",
    )
    parser.add_argument(
        "--require-faster", action="store_true",
        help="require a paired median speedup above 1.0 and a majority of wins vs Rust columns",
    )
    args = parser.parse_args()
    if args.samples < 6 or args.samples % 6:
        parser.error("--samples must be a positive multiple of six")
    if args.archive and (args.archive.exists() or not args.archive.parent.is_dir()):
        parser.error("--archive requires a new directory in an existing directory")
    if args.thread_cpu and sys.platform not in ("darwin", "linux"):
        parser.error("--thread-cpu requires the macOS or Linux clock in the fixture")
    if args.trials_csv and (args.trials_csv.exists() or not args.trials_csv.parent.is_dir()):
        parser.error("--trials-csv requires a new file in an existing directory")

    print(platform.platform(), flush=True)
    versions = {}
    for tool in ("clang", "rustc"):
        versions[tool] = subprocess.check_output([tool, "--version"], text=True).strip()
        print(versions[tool], flush=True)
    with tempfile.TemporaryDirectory(prefix="makoto-reconciliation-") as tmp:
        root = Path(tmp)
        pkg = root / "package"
        shutil.copytree(args.package / "src", pkg / "src")
        manifest = (args.package / "Kamotsu.toml").read_bytes()
        if args.services:
            for old, new in [
                (b'makoto = "0.1.0"', b'makoto = "0.2.0"'),
                (b'proof_profile = "makoto-linear/3"', b'proof_profile = "makoto-linear/4"'),
            ]:
                if manifest.count(old) != 1:
                    parser.error(f"expected one {old.decode()} in the source manifest")
                manifest = manifest.replace(old, new)
        (pkg / "Kamotsu.toml").write_bytes(manifest)
        for source in ("selfcheck.rs", "oracles.rs", "timing.rs"):
            shutil.copyfile(args.package / "selfcheck" / source, root / source)
        shutil.copyfile(HERE / "main.rs", root / "main.rs")
        for binary in ("kamotsu", "makotoc"):
            shutil.copy2(args.tools / binary, root / binary)

        def run(*cmd, **kwargs):
            subprocess.run(cmd, cwd=root, check=True, **kwargs)

        run("./kamotsu", "--version")
        # Older 0.1 tools predate the review protocol. A rehearsal only
        # applies to disposable benchmark inputs and grants no approval.
        help_text = subprocess.run(["./kamotsu", "--help"], cwd=root, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, check=True).stdout
        local = ["--unreviewed"] if b"--unreviewed" in help_text else []
        if local:
            print("Local benchmark rehearsal without a specification review.", flush=True)
        run("./kamotsu", "--package", pkg, "build", "--release", "--native-proofs", *local)
        artifact = pkg / "target" / "release" / NAME
        run("./kamotsu", "--package", pkg, "verify", *local, artifact.with_suffix(".ofuda"), artifact)
        with (root / "kernel.c").open("wb") as out:
            run("./makotoc", "emit-c", "--library", "--release", pkg, stdout=out)
        for path in [root / "kernel.c", *sorted(root.glob("*.rs"))]:
            print(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.name}", flush=True)

        for build in compile_commands(args.thread_cpu):
            run(*build)
        command = ["./measure", str(args.samples)]
        if args.archive:
            command.append("trials.csv")
        elif args.trials_csv:
            command.append(str(args.trials_csv.absolute()))
        measure = subprocess.run(command, cwd=root, stdout=subprocess.PIPE if args.archive else None)
        if args.archive:
            sys.stdout.buffer.write(measure.stdout)
            sys.stdout.buffer.flush()
        if measure.returncode not in (0, 2):
            measure.check_returncode()
        if args.archive:
            archive(root, args, versions, measure)
            if args.trials_csv:
                with args.trials_csv.open("xb") as out:
                    out.write((root / "trials.csv").read_bytes())
        if args.mutations:
            (pkg / "rejection").mkdir()
            driver = pkg / "rejection" / "mutants.py"
            shutil.copyfile(args.package / "rejection" / "mutants.py", driver)
            run(sys.executable, driver, "--kamotsu", root / "kamotsu", "--work", root / "mutants")

        # Run the rejection corpus even when the speed comparison fails.
        if measure.returncode == 2 and args.require_faster:
            raise SystemExit("Makoto did not beat Rust columns on this run.")


if __name__ == "__main__":
    main()
