"""Recheck suspended caller slots over the merged scalar and loan interpreters."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

import loan_weights as weights

machine, check = weights.machine, weights.check
BORROW = "Makoto.S1.Loans.Nested.Borrow."
NS = BORROW + "Joint.Vacancy."
HAND = ("LoanVacancyRestore", "LoanVacancyStep", "LoanVacancyTrace",
        "LoanVacancyControls", "LoanVacancyChecked")
TARGETS = ("vacant", "untouched", "restore_same", "ordered", "empty", "finish", "action",
           "edge", "paths", "progress", "agree", "follows", "total", "observed", "count",
           "Samples.suspended", "Samples.returns", "Samples.refusals")
VM = ["4785 transitions, 266 returns, 5832 vacant slots observed, peak 2."] * 3
PIN = "d37e8e2c66c22350c72525601b41bb8859ac0f8c31f1137be3de0b7295adec6d"


def independent():
    """Require both sets of combined receipt proofs in the execution theorem."""
    need = [BORROW + "Sequence.Certificates.Link.Combined.closed",
            BORROW + "Sequence.Demo.equivalent", weights.NS + ".safe",
            NS + "total", NS + "observed", NS + "progress", NS + "restore_same"]
    native = "Makoto.S1.CoreVC.Native.Example."
    avoid = [BORROW + "Joint." + k for k in ("Dispatch.proved", "Dispatch.scalar",
                                            "Dispatch.count_all", "Combined.count_result")]
    avoid.extend(native + "CheckedMixed." + k for k in ("entire", "replayed", "all_inputs"))
    for i in range(8):
        need.append(weights.rebase.NS + f".decoded{17+i}")
        avoid.extend(native + f"Goal{i}." + k for k in ("ws", "receipt", "accepted", "certified"))

    def names(xs):
        return ",\n      ".join("`" + name for name in xs)

    return """
set_option maxHeartbeats 100000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut seen : NameSet := {}
  let mut todo := #[`Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy.count]
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some decl := env.find? n | throwError "missing declaration {n}"
    for dep in decl.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for n in #[NEEDED] do
    unless seen.contains n do throwError "missing execution dependency {n}"
  for n in #[FORBIDDEN] do
    if seen.contains n then throwError "unexpected previous result {n}"
""".replace("NEEDED", names(need)).replace("FORBIDDEN", names(avoid))


def extension():
    new = {name: (machine.HERE / f"{name}.lean").read_text() for name in HAND}
    audit = machine.scalar.verified.theorem_audit(
        sorted(new), [NS + key for key in TARGETS], ["LoanVacancyChecked", "LoanVacancyControls"]) + independent()
    return new, audit, (machine.HERE / "LoanVacancyExercise.lean").read_text()


def projection(bundle, combined, traces, prefix):
    common = machine.parents(bundle)
    old = machine.closure(common, ("CoreVCMixedCaller", "BorrowCertLinked", "AxiomCheck"))
    joint, _, _, release = machine.extension(old, combined)
    rebased = weights.rebase.extension(combined, bundle / "ownership", prefix)[0]
    scalar, _, report = weights.extension(bundle, combined, traces)
    claims = dict(LoanCounterClaims=weights.claims.source(bundle, combined)[0],
                  LoanCounterGoals=(machine.HERE / "LoanCounterGoals.lean").read_text())
    new, audit, exercise = extension()
    for group in (joint, rebased, scalar, claims, new, {"LoanVacancyExercise": exercise}):
        check(not common.keys() & group.keys(), "ambiguous module")
        common.update(group)
    sources = machine.closure(common, ("LoanVacancyExercise", "LoanVacancyControls"))
    check(new.keys() <= sources.keys(), "orphaned proof module")
    prior = {name: text for name, text in sources.items() if name not in new and name != "LoanVacancyExercise"}
    inputs = dict(prior=machine.digests(prior), extension=machine.digests(new),
                  extra=machine.digests(dict(audit=audit, exercise=exercise)),
                  release=release, scalar=report["summary"], controls=7)
    return prior, new, audit, exercise, inputs


def summary(inputs, replay, assumptions, vm):
    check(vm == VM, "unexpected physical stack observations")
    base = json.loads(weights.rebase.summary(inputs, replay, assumptions))
    return machine.scalar.canonical(dict(base, vm=vm))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--combined", type=Path, required=True)
    parser.add_argument("--observed", type=Path, required=True, help="last eight production traces")
    parser.add_argument("--rebase-observed", type=Path, required=True, help="first 16 production traces")
    parser.add_argument("--checked-dependencies", type=Path, action="append",
                        help="trust already checked parent objects with matching regenerated sources")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    parser.add_argument("--emit", type=Path, help="write the regenerated Lean sources to a fresh directory")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--report", type=Path)
    mode.add_argument("--check-report", type=Path)
    args = parser.parse_args()
    check(not args.report or not args.report.exists(), "choose a new report path")
    check(not (args.check_report and args.checked_dependencies), "offline comparison cannot use compiled objects")
    prior, new, audit, exercise, inputs = projection(args.bundle.resolve(), args.combined.resolve(),
                                                      weights.read(args.observed), weights.read(args.rebase_observed))
    print(len(prior), "parent modules and", len(new), "physical stack proof modules.", flush=True)
    if args.emit:
        args.emit.mkdir()
        for name, code in {**prior, **new, "LoanVacancyExercise": exercise, "LoanVacancyAudit": audit}.items():
            dest = args.emit / machine.loans.proof.file(name)
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_text(code)
    if args.check_report:
        raw = args.check_report.read_bytes()
        check(sha256(raw).hexdigest() == PIN, "changed report")
        saved = json.loads(raw)
        check(raw == summary(inputs, saved["replay"], saved["assumptions"], saved["vm"]),
              "changed input or proof")
        print("Matched proof, release, observations and report. No Lean execution in this mode.")
        return
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="loan-vacancy-") as tmp:
        tree = Path(tmp).resolve()
        if args.checked_dependencies:
            machine.load_dependencies(tree, args.checked_dependencies, prior)
            print("Using previously checked parent objects.", flush=True)
        else:
            machine.replay(tree, prior, args.jobs)
        replay = machine.replay(tree, new, args.jobs)
        assumptions = machine.execute(tree, ["--stdin"], audit)
        (tree / "LoanVacancyExercise.lean").write_text(exercise)
        vm = machine.execute(tree, ["--run", "LoanVacancyExercise.lean"])
    raw = summary(inputs, replay, assumptions, vm)
    with args.report.open("xb") as stream:
        stream.write(raw)
    print(*vm, *assumptions, sep="\n")
    print("Replay report", sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
