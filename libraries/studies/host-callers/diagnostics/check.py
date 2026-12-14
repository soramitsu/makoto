"""Regenerate trial goals, inspect public example coverage and run the original configuration suite."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]
sys.path[:0] = [str(WORKSPACE), str(HERE.parent)]
from libraries.studies.qualification import isolated_env
from report import read_export


def compile_driver(work):
    target = work / "target"
    subprocess.run(["cargo", "build", "--release", "--locked", "--offline", "--lib",
                    "-p", "kamotsu", "-p", "makoto-core", "-p", "makoto-interp", "-p", "ofuda",
                    "--target-dir", target], cwd=WORKSPACE, check=True)
    lib = target / "release"
    binary = work / "trial"
    args = ["rustc", "--edition=2021", "-Dwarnings", "-L", f"dependency={lib / 'deps'}"]
    for crate in ("kamotsu", "makoto_core", "makoto_interp", "ofuda"):
        args.extend(["--extern", f"{crate}={lib / ('lib' + crate + '.rlib')}"])
    subprocess.run([*args, HERE / "trial.rs", "-o", binary], cwd=WORKSPACE, check=True)
    return binary


def check_baseline(rows, lines, baseline):
    """Require the same goal inventory. Accept improvements, reject any new gap."""
    digest = hashlib.sha256()
    for key, row in rows.items():
        digest.update(f"{key}\t{row['class']}\n".encode())
    if digest.hexdigest() != baseline["ordered_ids_and_classes"]:
        raise ValueError("Review the configuration obligation IDs and classes")
    pending = {key for key, row in rows.items() if not row["replayed"]}
    reopened = pending - set(baseline["open_assertions"])
    if reopened:
        raise ValueError(f"New open configuration goals: {sorted(reopened)}")
    allowed = {(code, "missing", name) for name in baseline["unpaired"]
               for code in ("O0913", "O0914")}
    cases = []
    for line in lines[1:]:
        fields = tuple(line.split("\t"))
        if fields[0] == "all cases":
            cases.append(fields[1:3])
        elif fields[0] != "open items" and fields not in allowed:
            raise ValueError(f"New configuration specification gap: {line}")
    if cases != [(f"{baseline['tests']} tests", f"{baseline['examples']} examples")]:
        raise ValueError(f"Review configuration case counts: {cases}")


def inspect(driver, directory, env, *, regressions=False):
    name, _, tree, rows = read_export(directory)
    inventory = [tree]
    for key, row in rows.items():
        status = "proved" if row["replayed"] else "open"
        inventory.append("\t".join([key, row["class"], row["goal_digest"], status]))
    result = subprocess.run([driver, directory / name], cwd=directory, env=env, text=True,
                            input="\n".join(inventory) + "\n", stdout=subprocess.PIPE, check=True)
    lines = result.stdout.splitlines()
    if not lines or not lines[0].startswith(f"{name}\t{len(rows)} goals\t"):
        raise ValueError(f"Wrong diagnostic inventory for {name}")
    print(result.stdout, end="")
    if regressions:
        if name != "iroha_config":
            raise ValueError("Expected an iroha_config export for the configuration baseline")
        check_baseline(rows, lines, json.loads((HERE / "configuration.json").read_bytes()))
        subprocess.run([driver, directory / name, "--check-paths"], env=env, check=True)
    reasons = Counter()
    for line in lines[1:]:
        code, category, *_ = line.split("\t")
        if code not in ("open items", "all cases"):
            reasons[(code, category)] += 1
    for (code, category), count in sorted(reasons.items()):
        print(f"{name} {code} {category} for {count} functions")
    return any(not row["replayed"] for row in rows.values()) or bool(reasons)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", nargs="+", type=Path, help="trial directories with coverage.json")
    parser.add_argument("--driver", type=Path, help="use a previously built trial.rs diagnostic")
    parser.add_argument("--check-paths", action="store_true",
                        help="only check the two configuration readers with zero scratch space")
    parser.add_argument("--config-regressions", action="store_true",
                        help="check reader boundaries and reject new proof or example gaps in iroha_config")
    parser.add_argument("--require-complete", action="store_true",
                        help="fail on any open source goal or unmet package specification rule")
    args = parser.parse_args()
    if args.check_paths and (args.require_complete or args.config_regressions):
        parser.error("--check-paths does not measure proof coverage")
    with tempfile.TemporaryDirectory(prefix="makoto-host-study-") as tmp:
        work = Path(tmp).resolve()
        if args.driver:
            driver = work / "trial"
            shutil.copy2(args.driver, driver)
        else:
            driver = compile_driver(work)
        env = isolated_env(work)
        env.setdefault("KAMOTSU_JOBS", "3")
        if args.check_paths:
            for directory in args.export:
                subprocess.run([driver, directory.resolve() / "iroha_config", "--check-paths"],
                               env=env, check=True)
            return
        incomplete = [d.name for d in args.export
                      if inspect(driver, d.resolve(), env, regressions=args.config_regressions)]
        if args.require_complete and incomplete:
            sys.exit("Open source goals or specification requirements in " + ", ".join(incomplete))


if __name__ == "__main__":
    main()
