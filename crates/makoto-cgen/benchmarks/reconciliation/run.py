#!/usr/bin/env python3
"""Check and time the external fee reconciliation fixture on one million receipts."""

import argparse
import hashlib
import platform
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
NAME = "niue_fee_reconciliation"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, help="reconciliation package with selfcheck/")
    parser.add_argument("--tools", type=Path, default=Path("target/release"))
    parser.add_argument("--samples", type=int, default=60)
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
    if args.thread_cpu and sys.platform not in ("darwin", "linux"):
        parser.error("--thread-cpu requires the macOS or Linux clock in the fixture")
    if args.trials_csv and (args.trials_csv.exists() or not args.trials_csv.parent.is_dir()):
        parser.error("--trials-csv requires a new file in an existing directory")

    print(platform.platform(), flush=True)
    subprocess.run(["clang", "--version"], check=True)
    subprocess.run(["rustc", "--version"], check=True)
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

        run(
            "clang", "-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin",
            "-c", "kernel.c", "-o", "kernel.o",
        )
        run(
            "rustc", "--edition=2021", "--cfg", "inline_port",
            *(["--cfg", "thread_cpu"] if args.thread_cpu else []), "-C", "opt-level=3",
            "-C", "codegen-units=1", "-C", "lto=fat", "-C", "link-arg=kernel.o",
            "main.rs", "-o", "measure",
        )
        command = ["./measure", str(args.samples)]
        if args.trials_csv:
            command.append(str(args.trials_csv.absolute()))
        measure = subprocess.run(command, cwd=root)
        if measure.returncode not in (0, 2):
            measure.check_returncode()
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
