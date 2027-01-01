#!/usr/bin/env python3
"""Build the external fee reconciliation release, then check and time its kernel.

The release and its proofs come from the selected Kamotsu and makotoc. The
correctness checks, independent references and trials are Makoto programs
under driver/. Archives from the earlier compiled control stay readable.
"""

import argparse
import atexit
from functools import lru_cache
import hashlib
import json
import os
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


def archived_commands(kind):
    """Read the build commands recorded by the archived comparisons.

    They describe how the retained programs were made. Nothing runs them.
    """
    return json.loads((HERE / "archived-commands.json").read_bytes())[kind]


def verdicts(out):
    """Apply the elapsed gate to every fresh trial set: a median win and a majority."""
    from statistics import median
    import paired_stats
    seen, rows = set(), []
    for path in sorted(out.glob("*/*.csv")):
        if path.name not in ("first-chain.csv", "repeat-chain.csv", "first-mixes.csv",
                             "repeat-mixes.csv", "seeds.csv"):
            continue
        for name, block in paired_stats.read_blocks(path, seen=seen).items():
            ratio = median(reference / makoto for makoto, reference, _, _ in block)
            wins = sum(makoto < reference for makoto, reference, _, _ in block)
            rows.append((f"{path.parent.name}/{path.stem}/{name}", ratio, wins, len(block),
                         ratio > 1 and 2 * wins > len(block)))
    if not rows:
        raise ValueError("no fresh trials")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, help="reconciliation package")
    parser.add_argument("--tools", type=Path, required=True, help="directory with kamotsu and makotoc")
    parser.add_argument("--out", type=Path, required=True, help="new directory for the release and study")
    parser.add_argument("--samples", type=int, default=120, help="pairs per trial, a multiple of twelve")
    parser.add_argument("--references", help="references to time, separated by spaces")
    parser.add_argument("--boundaries", action="store_true", help="check without timing")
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
        help="require a paired median speedup above 1.0 and a majority of wins on every trial set",
    )
    args = parser.parse_args()
    if args.samples < 12 or args.samples % 12:
        parser.error("--samples must be a positive multiple of twelve")
    if args.out.exists() or not args.out.parent.is_dir():
        parser.error("--out requires a new directory in an existing directory")
    if args.boundaries and args.require_faster:
        parser.error("--require-faster needs timings")

    # The offline P4 kit has only the checks above.
    sys.path.insert(0, str(HERE.parents[3] / "scripts"))
    from service_releases import private_compiler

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
        kamotsu = private_compiler(args.tools / "kamotsu", root)
        makotoc = kamotsu.with_name("makotoc")

        def run(*cmd, **kwargs):
            subprocess.run(cmd, cwd=root, check=True, **kwargs)

        run(kamotsu, "--version")
        # Older 0.1 tools predate the review protocol. A rehearsal only
        # applies to disposable benchmark inputs and grants no approval.
        help_text = subprocess.run([kamotsu, "--help"], cwd=root, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, check=True).stdout
        local = ["--unreviewed"] if b"--unreviewed" in help_text else []
        if local:
            print("Local benchmark rehearsal without a specification review.", flush=True)
        run(kamotsu, "--package", pkg, "build", "--release", "--native-proofs", *local)
        artifact = pkg / "target" / "release" / NAME
        run(kamotsu, "--package", pkg, "verify", *local, artifact.with_suffix(".ofuda"), artifact)
        with (root / "kernel.c").open("wb") as out:
            run(makotoc, "emit-c", "--library", "--release", pkg, stdout=out)
        for file in (kamotsu, makotoc, root / "kernel.c"):
            print(f"{hashlib.sha256(file.read_bytes()).hexdigest()}  {file.name}", flush=True)

        command = ["sh", HERE / "driver/study.sh", "--samples", str(args.samples)]
        if args.references:
            command += ["--references", args.references]
        if args.boundaries:
            command.append("--boundaries")
        study = args.out.absolute()
        run(*command, root / "kernel.c", study)
        for name in ("src", "target/release", "Kamotsu.toml", "Kamotsu.lock"):
            source, target = pkg / name, study / "package" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            (shutil.copytree if source.is_dir() else shutil.copyfile)(source, target)
        rows = [] if args.boundaries else verdicts(study)
        for name, ratio, wins, pairs, faster in rows:
            print(f"{name}: {ratio:.4f}x, {wins}/{pairs} wins, {'faster' if faster else 'missed'}")
        if args.mutations:
            (pkg / "rejection").mkdir()
            driver = pkg / "rejection" / "mutants.py"
            shutil.copyfile(args.package / "rejection" / "mutants.py", driver)
            run(sys.executable, driver, "--kamotsu", kamotsu, "--work", root / "mutants")

        # Run the rejection corpus even when the speed comparison fails.
        if args.require_faster and not all(row[-1] for row in rows):
            raise SystemExit("Makoto did not beat every reference on this run.")


if __name__ == "__main__":
    main()
