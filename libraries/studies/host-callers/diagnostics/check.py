"""Regenerate trial goals, inspect public example coverage and run the original configuration suite."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]
sys.path[:0] = [str(WORKSPACE), str(HERE.parent)]
from libraries.studies.qualification import isolated_env
from report import CLOSED_TESTS, MODULAR, read_export
from contracts import inventory as contract_inventory


def compile_driver(work, name="trial"):
    target = work / "target"
    subprocess.run(["cargo", "build", "--release", "--locked", "--offline", "--lib",
                    "-p", "kamotsu", "-p", "makoto-core", "-p", "makoto-interp", "-p", "ofuda", "-p", "ukehi",
                    "--target-dir", target], cwd=WORKSPACE, check=True)
    lib = target / "release"
    # The work directory can already contain a package named after the driver.
    binary = lib / name
    args = ["rustc", "--edition=2021", "-Dwarnings", "-L", f"dependency={lib / 'deps'}"]
    for crate in ("kamotsu", "makoto_core", "makoto_interp", "ofuda", "ukehi"):
        args.extend(["--extern", f"{crate}={lib / ('lib' + crate + '.rlib')}"])
    subprocess.run([*args, HERE / f"{name}.rs", "-o", binary], cwd=WORKSPACE, check=True)
    return binary


def check_comparisons(output, expected, *, cases=None):
    """An empty or outdated prebuilt driver can exit successfully without running the cases."""
    if cases is not None:
        tests, examples = cases
        summary, _, output = output.partition("\n")
        if not re.fullmatch(rf"{tests} tests, {examples} examples and [1-9][0-9]* checks held", summary):
            raise ValueError(f"Unexpected test and example counts: {summary!r}")
    matched = {}
    for line in output.splitlines():
        result = re.fullmatch(r"(.+) matched ([1-9][0-9]*) (?:cases?|calls?) \([1-9][0-9]* checks held\)", line)
        if result:
            operation, count = result.groups()
        elif result := re.fullmatch(r"([1-9][0-9]*) calls matched with [1-9][0-9]* checks held", line):
            operation, count = "total", result[1]
        elif cases is not None or "matched" in line:
            raise ValueError(f"Invalid comparison result {line}")
        else:
            continue
        if operation in matched:
            raise ValueError(f"Duplicate comparison result for {operation}")
        matched[operation] = int(count)
    if matched != expected:
        raise ValueError(f"Unexpected driver comparisons {matched}, expected {expected}")


def check_record_comparisons(output, expected):
    """Reject a prebuilt record driver that ran a sample or skipped contracts."""
    summary = output.splitlines()[-1] if output else ""
    if not re.fullmatch(re.escape(expected) + r"[1-9][0-9]* checks held\)", summary):
        raise ValueError(f"Expected full record comparison coverage, got {summary!r}")


def run_comparisons(kind, binary, package, tree, data, expected, *, cases=None):
    with tempfile.TemporaryDirectory(prefix=f"{kind}-") as tmp:
        work = Path(tmp).resolve()
        driver = binary.resolve() if binary else compile_driver(work, kind)
        output = subprocess.check_output([driver, package, tree], cwd=work, input=data,
                                         env=isolated_env(work)).decode()
        check_comparisons(output, expected, cases=cases)
        print(output, end="")


def ordered_ids_and_classes(rows):
    digest = hashlib.sha256()
    for key, row in rows.items():
        digest.update(f"{key}\t{row['class']}\n".encode())
    return digest.hexdigest()


def check_baseline(rows, lines, baseline, *, linked=False):
    """Require the same goal inventory. Accept improvements, reject any new gap."""
    modules = baseline.get("modules")
    if modules:
        def selected(key):
            return key.partition("::")[0] in modules

        rows = {key: row for key, row in rows.items() if selected(key)}
        lines = [lines[0], *(line for line in lines[1:] if selected(line.split("\t")[-1]))]
    if ordered_ids_and_classes(rows) != baseline["ordered_ids_and_classes"]:
        raise ValueError("Review the trial obligation IDs and classes")
    pending = {key for key, row in rows.items() if not row["replayed"]}
    allowed_open = baseline["open_goals"] if "open_goals" in baseline else baseline["open_assertions"]
    reopened = pending - set(allowed_open)
    if reopened:
        raise ValueError(f"New open trial goals: {sorted(reopened)}")
    allowed = {(code, "missing", name) for name in baseline["unpaired"]
               for code in ("O0913", "O0914")}
    cases = []
    for line in lines[1:]:
        fields = tuple(line.split("\t"))
        if fields[0] == "all cases":
            cases.append(fields[1:3])
        elif fields[0] != "open items" and fields not in allowed:
            raise ValueError(f"New trial specification gap: {line}")
    if modules:
        return
    if lines[0].split("\t")[-1] != f"{baseline['public_functions']} public functions":
        raise ValueError("Review the linked public function count")
    if not linked and cases != [(f"{baseline['tests']} tests", f"{baseline['examples']} examples")]:
        raise ValueError(f"Review configuration case counts: {cases}")


def check_linked(rows, lines, scopes, remainder):
    """Cover the entire linked program without listing scoped exceptions twice."""
    if "modules" in remainder:
        raise ValueError("The linked inventory must cover every module")
    modules = {name for scope in scopes for name in scope["modules"]}
    for key in remainder["open_goals"] + remainder["unpaired"]:
        if key.partition("::")[0] in modules:
            raise ValueError(f"Use the module baseline for {key}")
    pending = set(remainder["open_goals"])
    missing = set(remainder["unpaired"])
    for scope in scopes:
        pending.update(scope.get("open_goals", scope.get("open_assertions", [])))
        missing.update(scope["unpaired"])
    check_baseline(rows, lines, dict(remainder, open_goals=pending, unpaired=missing), linked=True)


def open_inventory(name, modules, rows, lines):
    """Bind the item kind and source location to each open ID in report order."""
    pending = [key for key, row in rows.items() if not row["replayed"]]
    locations = [line.split("\t")[1:] for line in lines if line.startswith("open goal\t")]
    if [record[0] for record in locations] != pending:
        raise ValueError(f"Wrong open goal inventory for {name}")
    for key, kind, location in locations:
        row = rows[key]
        scope = "root" if key.partition("::")[0] in modules else "dependency"
        yield (name, scope, kind, location, row["class"], key, row["goal_digest"], row["open_reason"])


def regression_files(name, baseline):
    """Select reviewed scopes for one linked program, reusing a single regenerated inventory."""
    if name == "iroha_config":
        files = {"configuration": "configuration.json"}
    elif name in ("iroha", "iroha_p2p"):
        files = {"records": "records.json", "consensus": "consensus.json"}
        for scope in ("shared", "streams", "boundaries", "interfaces"):
            files[scope] = f"{scope}-{name}.json"
    else:
        raise ValueError(f"Unknown trial {name}")
    if baseline == "all":
        return list(files.values())
    if baseline not in files:
        raise ValueError(f"The {baseline} baseline does not cover {name}")
    return [files[baseline]]


def inspect(driver, directory, env, *, baseline=None, opened=None, profile=MODULAR):
    name, modules, tree, rows = read_export(directory, profile=profile)
    inventory = [tree]
    for key, row in rows.items():
        status = "proved" if row["replayed"] else "open"
        inventory.append("\t".join([key, row["class"], row["goal_digest"], status]))
    args = [driver, directory / name]
    if opened is not None:
        args.append("--open-goals")
    result = subprocess.run(args, cwd=directory, env=env, text=True,
                            input="\n".join(inventory) + "\n", stdout=subprocess.PIPE, check=True)
    lines = result.stdout.splitlines()
    if not lines or not lines[0].startswith(f"{name}\t{len(rows)} goals\t"):
        raise ValueError(f"Wrong diagnostic inventory for {name}")
    if opened is not None:
        opened.extend(open_inventory(name, modules, rows, lines))
        lines = [line for line in lines if not line.startswith("open goal\t")]
    print("\n".join(lines))
    print(f"{name} proof profile {profile}")
    contract = contract_inventory().get(name)
    strengthened = contract and tree == contract["strengthened"] and profile == MODULAR
    if baseline == "contracts" and not strengthened:
        raise ValueError(f"Expected the strengthened /4 sources for {name}")
    if strengthened and baseline:
        # A zero-open inventory over the entire closure supersedes the
        # scoped exceptions in the earlier trial reports.
        if len(rows) != contract["total"]:
            raise ValueError(f"Changed obligation count for {name}")
        check_baseline(rows, lines, contract, linked=name != "iroha_config")
        if name == "iroha_config":
            subprocess.run([driver, directory / name, "--check-paths"], env=env, check=True)
    elif baseline:
        scopes = []
        for filename in regression_files(name, baseline):
            try:
                scope = json.loads((HERE / filename).read_bytes())
                check_baseline(rows, lines, scope)
                scopes.append(scope)
            except ValueError as error:
                raise ValueError(f"{name} {filename}: {error}") from error
        if name == "iroha_config":
            subprocess.run([driver, directory / name, "--check-paths"], env=env, check=True)
        elif baseline == "all":
            check_linked(rows, lines, scopes, json.loads((HERE / f"linked-{name}.json").read_bytes()))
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
    parser.add_argument("--closed-tests", action="store_true",
                        help=f"require {CLOSED_TESTS} on all trial exports (default {MODULAR})")
    parser.add_argument("--driver", type=Path, help="use a previously built trial.rs diagnostic")
    parser.add_argument("--open-goals", type=Path, metavar="FILE",
                        help="write all open goals with their Core item kinds and source locations as TSV")
    parser.add_argument("--check-paths", action="store_true",
                        help="only check the two configuration readers with zero scratch space")
    checks = parser.add_mutually_exclusive_group()
    checks.add_argument("--modular-contracts", dest="baseline", action="store_const", const="contracts",
                        help="require the strengthened /4 tree, ordered obligations and full coverage")
    checks.add_argument("--all-regressions", dest="baseline", action="store_const", const="all",
                        help="check all reviewed scopes applicable to each export in one pass")
    checks.add_argument("--config-regressions", dest="baseline", action="store_const", const="configuration",
                        help="check reader boundaries and reject new proof or example gaps in iroha_config")
    checks.add_argument("--record-regressions", dest="baseline", action="store_const", const="records",
                        help="reject new proof or example gaps in the linked record modules")
    checks.add_argument("--consensus-regressions", dest="baseline", action="store_const", const="consensus",
                        help="reject new gaps in consensus, genesis, transfer and BLAKE3 modules")
    checks.add_argument("--shared-regressions", dest="baseline", action="store_const", const="shared",
                        help="reject new proof or example gaps in arithmetic, checksum, HTTP and peer modules")
    checks.add_argument("--stream-regressions", dest="baseline", action="store_const", const="streams",
                        help="guard the digest, encoding, stream and peer arithmetic modules")
    checks.add_argument("--boundary-regressions", dest="baseline", action="store_const", const="boundaries",
                        help="guard block, transfer, keyed, request and genesis reader proofs and examples")
    checks.add_argument("--interface-regressions", dest="baseline", action="store_const", const="interfaces",
                        help="guard byte libraries, accounts, query encoders and stream interfaces")
    parser.add_argument("--require-complete", action="store_true",
                        help="fail on any open source goal or unmet package specification rule")
    args = parser.parse_args()
    if args.check_paths and (args.require_complete or args.baseline or args.open_goals or args.closed_tests):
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
        opened = [] if args.open_goals else None
        profile = CLOSED_TESTS if args.closed_tests else MODULAR
        incomplete = [d.name for d in args.export
                      if inspect(driver, d.resolve(), env, baseline=args.baseline, opened=opened, profile=profile)]
        if args.open_goals:
            with args.open_goals.open("w", encoding="utf-8", newline="") as output:
                writer = csv.writer(output, delimiter="\t", lineterminator="\n")
                writer.writerow(["trial", "scope", "kind", "location", "class", "id", "goal_digest", "open_reason"])
                writer.writerows(opened)
        if args.require_complete and incomplete:
            sys.exit("Open source goals or specification requirements in " + ", ".join(incomplete))


if __name__ == "__main__":
    main()
