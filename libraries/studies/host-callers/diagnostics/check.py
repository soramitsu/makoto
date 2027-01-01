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


def compile_tools(work):
    """Build the Makoto front end, goal generator, interpreter and package rules."""
    subprocess.run(["sh", HERE.parents[1] / "core.sh", work / "tools",
                    "makotoc", "core-obligations", "cases", "inspect"], check=True)
    return work / "tools"


def compile_driver(work, name, package, tree):
    """Build NAME.mkt with the modules of one exported tree, and their original tests beside it."""
    # The work directory can already contain a package named after the driver.
    (work / "drivers").mkdir(exist_ok=True)
    binary = work / "drivers" / name
    subprocess.run(["sh", HERE / "driver.sh", package, tree, binary, name], check=True)
    return binary


def run_driver(driver, name, tree, data, work):
    """Run the original tests, then require a false contract to stop the driver before using its answers."""
    env = isolated_env(work)
    # The transport tests need no peer. Deny any connection where the system can.
    guard = []
    if shutil.which("sandbox-exec"):
        guard = ["sandbox-exec", "-p", "(version 1) (allow default) (deny network*)"]
    subprocess.run([*guard, driver.with_name(driver.name + "-tests")], cwd=work, env=env,
                   stdin=subprocess.DEVNULL, check=True)
    control = subprocess.run([driver, "--contract-control"], cwd=work, env=env,
                             stdin=subprocess.DEVNULL, capture_output=True)
    if control.returncode == 0 or control.stdout + control.stderr != b"Makoto runtime check failed\n":
        raise ValueError("The driver does not enforce runtime contracts")
    # Some contracts recurse once for each byte of a frame.
    return subprocess.check_output(["sh", "-c", 'ulimit -s "$(ulimit -H -s)"; exec "$@"', "driver", driver, tree, name],
                                   cwd=work, input=data, env=env).decode()


def check_comparisons(output, expected, *, cases=None):
    """An empty or outdated prebuilt driver can exit successfully without running the cases."""
    summary, _, output = output.partition("\n")
    linked = re.fullmatch(r"([0-9]+) tests, ([0-9]+) examples", summary)
    if not linked or (cases is not None and tuple(map(int, linked.groups())) != cases):
        raise ValueError(f"Unexpected test and example counts: {summary!r}")
    matched = {}
    for line in output.splitlines():
        result = re.fullmatch(r"(.+) matched ([1-9][0-9]*) (?:cases?|calls?)", line)
        if not result:
            raise ValueError(f"Invalid comparison result {line}")
        operation, count = result.groups()
        if operation in matched:
            raise ValueError(f"Duplicate comparison result for {operation}")
        matched[operation] = int(count)
    if matched != expected:
        raise ValueError(f"Unexpected driver comparisons {matched}, expected {expected}")


def check_record_comparisons(output, expected):
    """Reject a prebuilt record driver that ran a sample of the cases."""
    summary = output.splitlines()[-1] if output else ""
    if summary != expected:
        raise ValueError(f"Expected full record comparison coverage, got {summary!r}")


def run_comparisons(kind, binary, package, tree, data, expected, *, cases=None):
    with tempfile.TemporaryDirectory(prefix=f"{kind}-") as tmp:
        work = Path(tmp).resolve()
        driver = binary.resolve() if binary else compile_driver(work, kind, package, tree)
        output = run_driver(driver, kind, tree, data, work)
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


def check_paths(tools, directory, env):
    subprocess.run(["sh", HERE / "inspect.sh", tools, directory, "iroha_config", "--check-paths"],
                   env=env, stdin=subprocess.DEVNULL, check=True)


def inspect(tools, directory, env, *, baseline=None, opened=None, profile=MODULAR):
    name, modules, tree, rows = read_export(directory, profile=profile)
    inventory = []
    for key, row in rows.items():
        status = "proved" if row["replayed"] else "open"
        inventory.append("\t".join([key, row["class"], row["goal_digest"], status]))
    args = ["sh", HERE / "inspect.sh", tools, directory, name]
    if profile == CLOSED_TESTS:
        args.append("--closed-tests")
    if opened is not None:
        args.append("--open-goals")
    if name == "iroha_config":
        args.append("--run")
    linked = name in ("iroha", "iroha_p2p")
    if linked:
        args.append("--outcomes")
    result = subprocess.run(args, cwd=directory, env=env, text=True,
                            input="".join(line + "\n" for line in inventory), stdout=subprocess.PIPE, check=True)
    lines = result.stdout.splitlines()
    if not lines or not lines[0].startswith(f"{name}\t{len(rows)} goals\t"):
        raise ValueError(f"Wrong diagnostic inventory for {name}")
    if opened is not None:
        opened.extend(open_inventory(name, modules, rows, lines))
        lines = [line for line in lines if not line.startswith("open goal\t")]
    print("\n".join(lines))
    if linked:
        # The test programs of the drivers check the stated outcomes against the
        # contracts only. This run compares them with the returned values.
        if not lines[-1].startswith("all outcomes\t"):
            raise ValueError(f"The examples of {name} did not run")
        lines.pop()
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
            check_paths(tools, directory, env)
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
            check_paths(tools, directory, env)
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
    parser.add_argument("--tools", type=Path, help="use the programs that core.sh built in this directory")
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
        tools = args.tools.resolve() if args.tools else compile_tools(work)
        env = isolated_env(work)
        if args.check_paths:
            for directory in args.export:
                check_paths(tools, directory.resolve(), env)
            return
        opened = [] if args.open_goals else None
        profile = CLOSED_TESTS if args.closed_tests else MODULAR
        incomplete = [d.name for d in args.export
                      if inspect(tools, d.resolve(), env, baseline=args.baseline, opened=opened, profile=profile)]
        if args.open_goals:
            with args.open_goals.open("w", encoding="utf-8", newline="") as output:
                writer = csv.writer(output, delimiter="\t", lineterminator="\n")
                writer.writerow(["trial", "scope", "kind", "location", "class", "id", "goal_digest", "open_reason"])
                writer.writerows(opened)
        if args.require_complete and incomplete:
            sys.exit("Open source goals or specification requirements in " + ", ".join(incomplete))


if __name__ == "__main__":
    main()
