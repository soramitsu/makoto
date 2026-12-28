"""Reobserve nested Core loans, check all original claims and replay the Lean proof."""

import argparse
from functools import lru_cache
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import check
import production

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "nested_loan"
SUPPORT = "Makoto.Proof.Termination"
REGIONS = SOURCE / "observer/regions.json"
REGION_PLAN = json.loads(REGIONS.read_bytes())
MODULES = [m for m in REGION_PLAN["modules"] if m not in {"LoanControls", "LoanExample"}] + [
    "NestedLoan" + name for name in """
    Paths Writes Views Access Actions Batch Types Finish Typed Call Fixture FixtureTypes Controls
    """.split()
]
NAMES = """
Node.children Node.inject child_put window_put At.width At.written Path.Apart.symm Linked.apart
At.extractChild At.slice At.kept At.commute Supported.resolve Linked.descends Linked.align Linked.stable
Focus.viewed Focus.replay focus_of_read Focus.assigns Focus.writes Repack.exposes Repack.live
At.transferWidth Exposes.materialize Input.step Action.restore Fixed.after Fixed.link
Separated.symm Separated.paths Focus.off Focus.updated Input.after Action.readback Action.swap
pending Pending.reorder Pending.tail Pending.walk Walk.restores Pending.agrees Pending.readback
restore_any Typed.sequence Projects.image Formal.input Formal.output Linked.insert read_insert
Replies.returned Input.result finish routine Input.typed Action.typed Walk.typed typedFinish
setup goals sound
""".split() + ["Fixture." + name for name in """
prepared invoked replies executed overlap pastEnd empty
Declared.rowTyped Declared.call Declared.answers Declared.correct
""".split()] + ["Controls." + name for name in """
prepared replies capacities sameIndex prefixConflict unstableIndex reversed endEmpty
nonTerminal wrongLength missing unreadable wrongType overflow
""".split()]

# The observer reconstructs edited sources and checks the original Core
# and Ukehi bytes before any statement is used as a Lean declaration.
OBSERVER = SOURCE / "observer"
TEMPLATES = OBSERVER / "templates"
CONFIG = OBSERVER / "pins.json"
PLAN = json.loads(CONFIG.read_bytes())
CASES = ("Baseline", "Overlap", "PastEnd", "Copy", "Empty")
PINS = {name: PLAN[name]["inventory"] for name in CASES}
FIRST = "main::fan#s3.precondition.1"
SECOND = "main::fan#s3.precondition.2"
BRIDGES = ["NestedLoanProgram" + tail for tail in ("Claims", "Locals", "", "Table", "Refusal")]
PROOFS = """
octet valid wellFormed helperBounds inferred wp_emit checkedZero helperRun
wp_next helperGoals entering posted restoreCaller fanGoals allGoals correct inputUnique full
wp_source necessary noOverlap noPastEnd noEmpty
""".split()


@lru_cache(maxsize=1)
def observer_package():
    directory = TemporaryDirectory(prefix="s1-loan-observer-")
    subprocess.run([OBSERVER / "build.sh", directory.name], check=True)
    return directory


def native(command, name, *parts):
    exe = os.environ.get("S1_LOAN_OBSERVER")
    if not exe:
        exe = Path(observer_package().name) / "target/debug/s1_loans"
    with TemporaryDirectory(prefix="s1-loan-inputs-") as tmp:
        args = [exe, command, str(name)]
        for i, part in enumerate(parts):
            if isinstance(part, bytes):
                path = Path(tmp) / str(i)
                path.write_bytes(part)
                args.append(path)
            else:
                args.append(part)
        return subprocess.check_output(args)


def source_for(name):
    return native("source", name, SOURCE / "main.mkt", SOURCE / "dispatch.mkt.inc", SOURCE / "series.mkt.inc")


def checked(mode, name, raw, inventory, *extra):
    return native(mode, name, CONFIG, raw, inventory, SOURCE / "Definitions.lean.inc",
                  check.LEAN / "Makoto/Prelude.lean", *extra)


def check_coverage(name, inventory, rows):
    return int(native("coverage", name, CONFIG, inventory, production.canonical(rows)))


def coverage(tool, source, *, reject=False):
    """Check the original source with both Lean and the evidence cache unavailable."""
    with TemporaryDirectory(prefix="nested-coverage-") as tmp:
        package = Path(tmp)
        shutil.copyfile(HERE / "fixture/Kamotsu.toml", package / "Kamotsu.toml")
        (package / "src").mkdir()
        (package / "src/main.mkt").write_bytes(source)
        (package / "src/main.spec.mkt").write_bytes(b"")
        env = {**os.environ, "PATH": str(package / "empty"), "ELAN_HOME": str(package / "absent"),
               "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "1"}
        result = subprocess.run([tool, "--message-format", "json", "proof-coverage"],
                                cwd=package, env=env, capture_output=True)
        if result.returncode != int(reject):
            raise ValueError(f"unexpected coverage exit {result.returncode}: {result.stderr[-800:]!r}")
        rows = list(map(json.loads, result.stdout.splitlines()))
        reports = [r for r in rows if r["kind"] == "proof-coverage"]
        if reject:
            native("reject", "Wrong", production.canonical(rows))
            print("Rejected both attempts to pass ranges as fixed arrays (E0654)", flush=True)
            return None
        report, = reports
        return report["obligations"]


def generate(exe, work, tool, program=False):
    definitions = (SOURCE / "Definitions.lean.inc").read_text(encoding="utf-8")
    header = (TEMPLATES / "fixtureHeader.lean.in").read_text()
    runs = [("import NestedLoanProgramRefusal\n" if program else "") + header]
    link = TEMPLATES / "linked.lean.in" if program else b""
    goals = ["import Makoto.V2\n" + definitions, (TEMPLATES / "claimsHeader.lean.in").read_text()]
    names = list(NAMES)
    for name in CASES:
        source = source_for(name)
        count = PLAN[name]["count"]
        raw, info = production.observe(exe, work, source, b"", aggregate=True,
                                       flow_count=count, definitions=definitions)
        inventory = production.canonical(info)
        goals.append(checked("claims", name, raw, inventory).decode())
        print(f"Nested {name} {len(raw)} Core bytes, {count} goals, {info['core']}", flush=True)
        if tool:
            check_coverage(name, inventory, coverage(tool, source))
            production.verify_release(tool, raw, info, sources=(source, b""),
                                      open_ids=PLAN[name]["missing"], definitions=definitions)
        runs.append(native("fixture", name, raw, TEMPLATES / "fixture.lean.in", link).decode())
        names += [f"Fixture.{name}.{t}" for t in ("accepted", "execution")]
        names += [f"Fixture.Claims.{name}.goal{i}" for i in range(1, count + 1)]
    if tool:
        coverage(tool, source_for("Wrong"), reject=True)
    if program:
        names += ["Fixture.Bridge." + n for n in PROOFS]
        names += [f"Fixture.{name}.linked" for name in CASES]
    runs.append("end Makoto.S1.Loans.Nested.Fixture\n")
    goals.append("end Makoto.S1.Loans.Nested.Fixture.Claims\n")
    return "\n".join(runs), "\n".join(goals), ["Loans.Nested." + n for n in names]


def region_modules(exe, work, tool):
    """Observe both representations. The Makoto reader authenticates every input before projection."""
    observed = [(TEMPLATES / "regionHeader.lean.in").read_text()]
    goals = [(TEMPLATES / "regionClaims.lean.in").read_text()]
    for variant in ("Arrays", "Vector"):
        observed.append(f"namespace {variant}")
        goals.append(f"namespace {variant}.Claims")
        for name in ("Baseline", "Conflict", "Empty"):
            key = variant + name
            source = native("region-source", key, HERE / "loan/main.mkt")
            raw, info = production.observe(exe, work, source, b"", aggregate=True, flow_count=18)
            inventory = production.canonical(info)
            goals.append(native("region-claims", key, REGIONS, inventory, raw).decode())
            observed.append(native("region-witness", key, REGIONS, inventory, raw,
                                   TEMPLATES / "region.lean.in", TEMPLATES / f"region{name}.lean.in").decode())
            print(f"{variant} {name}: {len(raw)} Core bytes, {info['core']}", flush=True)
            if tool:
                if name == "Baseline":
                    rows = production.canonical(coverage(tool, source))
                    selected = json.loads(native("region-profile", key, REGIONS, inventory, rows))
                    print(f"18 coverage rows replayed, makoto-linear/4-vector-slice/1 used for {selected}", flush=True)
                production.verify_release(tool, raw, info, sources=(source, b""), open_ids=REGION_PLAN["open"][name])
        observed.append(f"end {variant}")
        goals.append(f"end {variant}.Claims")
    observed.append("end Makoto.S1.Loans.Regions.Core.Fixture\n")
    goals.append("end Makoto.S1.Loans.Regions.Core.Fixture\n")
    return "\n".join(observed), "\n".join(goals), REGION_PLAN["names"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--regions", action="store_true", help="audit multi-root array and vector loans")
    mode.add_argument("--program", action="store_true", help="include the whole-program bridge")
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--kamotsu", type=Path, help="verify release, locked rebuild and refusals")
    args = parser.parse_args()
    if args.jobs < 1 or (not args.regions and args.jobs > 5):
        parser.error("--jobs must be positive and at most 5 for nested audits")
    version = (check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    tool = args.kamotsu.resolve(strict=True) if args.kamotsu else None
    with TemporaryDirectory(prefix="s1-nested-") as tmp:
        work = Path(tmp)
        if tool:
            private = work / "kamotsu"
            shutil.copy2(tool, private)
            private.chmod(0o555)
            digest = sha256(private.read_bytes()).hexdigest()
            print(f"Frozen kamotsu sha256 {digest}", flush=True)
            tool = private
        exe = production.observer(work, HERE / "production.rs", args.release,
                                  extra_crates=("makoto_core", "serde_json"))
        if args.regions:
            runs, goals, names = region_modules(exe, work, tool)
        else:
            runs, goals, names = generate(exe, work, tool, args.program)
        if len(names) != len(set(names)):
            raise ValueError("duplicate audit conclusion")
        if not args.regions:
            check.SUPPORT[SUPPORT] = check.LEAN / "Makoto/Proof/Termination.lean"
        check.prepare(work, check.SUPPORT, REGION_PLAN["modules"] if args.regions else MODULES, args.jobs)
        if args.program:
            (work / "NestedLoanClaims.lean").write_text(goals, encoding="utf-8")
            check.replay(work, "NestedLoanClaims")
            for module in BRIDGES:
                shutil.copyfile(HERE / f"{module}.lean", work / f"{module}.lean")
                check.replay(work, module)
            (work / "NestedLoanProgramObserved.lean").write_text(runs, encoding="utf-8")
            check.replay(work, "NestedLoanProgramObserved")
            check.audit(work, ["AxiomCheck", "NestedLoanControls", "NestedLoanProgramObserved"], names)
        else:
            stem = "Loan" if args.regions else "NestedLoan"
            for module, source in ((stem + "Observed", runs), (stem + "Claims", goals)):
                (work / f"{module}.lean").write_text(source, encoding="utf-8")
                check.replay(work, module)
            imports = ["AxiomCheck", "LoanControls"] if args.regions else [
                "AxiomCheck", "NestedLoanCall", "NestedLoanControls"]
            check.audit(work, [*imports, stem + "Observed", stem + "Claims"], names)
        if tool and sha256(tool.read_bytes()).hexdigest() != digest:
            raise ValueError("compiler changed during audit")


if __name__ == "__main__":
    main()
