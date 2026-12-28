"""Stage the native LoanCounter claim, execution and final proof audits."""
import argparse
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_counter as counter
import loan_counter_rebase as rebase
import loan_machine as machine

HERE, check, digest = counter.HERE, counter.require, counter.digest
CASES = counter.CASES
PLANS = {name: json.loads((CASES / (name + ".json")).read_bytes())
         for name in ("direct", "control", "nested", "final")}
MODULES = PLANS["direct"]["modules"]
LAST = PLANS["final"]["modules"]
STRUCTURED = machine.PREFIX + "Combined.Structured."
SEQUENCE = "Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined."
DIRECT = "Makoto.S1.Loans.Nested.Borrow.Joint.Combined."
LITERAL = "Makoto.S1.Bridge.LoanGoals.Literal."
FIXTURE = PLANS["nested"]["fixture"]
ARCHIVE = PLANS["nested"]["archive"]
TRACE = PLANS["nested"]["trace"]
MUTATIONS = [(a, b, k.replace("count#s4.", "count#s5.")) for a, b, k in counter.MUTATIONS]


def literal(folder):
    counter.validate(folder)
    return counter.observe("literal", folder / "inventory.json",
                           CASES / "Literal.lean.in", CASES / "Item.lean.in").decode()


def source(bundle, folder):
    counter.validate(folder)
    # The two historical emitters used different Unicode escaping. Present
    # the same ordered JSON representation to the borrower comparison.
    def inventory(path):
        return machine.scalar.base.production.canonical(json.loads(path.read_bytes()))

    current = inventory(folder / "inventory.json")
    first = inventory(bundle / "ownership/s1/nested-indices/Index1.inventory.json")
    raw = counter.observe("goals", current, bundle / "mixed/Count/inventory.json", CASES / "Claims.lean.in", first)
    counts, text = raw.split(b"\n", 1)
    kept, omitted = map(int, counts.split())
    return text.decode(), dict(borrowed=16, arithmetic=8, retained=kept, dropped=omitted, controls=7)


def goals(args):
    text, counts = source(args.bundle, args.combined)
    inputs = machine.closure(machine.parents(args.bundle), ["CoreVCMixedAuthenticated"])
    extra = {"LoanCounterGoals": (HERE / "LoanCounterGoals.lean").read_text(), "LoanCounterClaims": text}
    with TemporaryDirectory(prefix="counter-claims-") as tmp:
        work = Path(tmp).resolve()
        if args.trusted:
            machine.load_dependencies(work, args.trusted, inputs)
            print(f"Trusting {len(inputs)} source-matched local objects.")
        logs = machine.replay(work, extra if args.trusted else inputs | extra, args.jobs)
    results = {k: logs[k] for k in extra}
    counter.observe("claims_log", machine.scalar.canonical([row for rows in results.values() for row in rows]))
    report = dict(**counts, trusted=len(inputs) if args.trusted else 0,
                  modules=machine.digests(inputs | extra), reports=results)
    args.out.mkdir()
    (args.out / "LoanCounterClaims.lean").write_text(text)
    (args.out / "report.json").write_bytes(machine.scalar.canonical(report))
    print(counts)


def validate(folder):
    return counter.validate(folder, fixture=FIXTURE, archive=ARCHIVE, total=27)


def trace(data):
    return counter.check_trace(data, trace=TRACE)


def release(args):
    check(args.kamotsu and args.observer, "release requires the frozen tools")
    with TemporaryDirectory(prefix="loan-release-") as tmp:
        work = Path(tmp).resolve()
        rejected = counter.produce(work, args.nested, args.kamotsu, args.observer,
                                   fixture=FIXTURE, mutations=MUTATIONS)
        result = counter.interpreter(work, args.nested, args.trace, verify=trace)
        print(validate(args.nested), result, rejected)


def inputs(bundle, combined, *, control=False):
    counter.validate(combined)
    parents = machine.closure(machine.parents(bundle), ("CoreVCMixedCaller", "BorrowCertLinked", "AxiomCheck"))
    helper, _, _, _ = machine.extension(parents, combined)
    prior = machine.closure(parents | helper, ["LoanMachineSuspend"])
    key = "control" if control else "direct"
    if control:
        prior = prior | {name: (HERE / (name + ".lean")).read_text() for name in MODULES}
    return execution_sources(key, prior)


def execution_sources(stage, prior, nested=None):
    plan = PLANS[stage]
    modules = {name: (HERE / (name + ".lean")).read_text() for name in plan["modules"]
               if name != "LoanControlNested"}
    if nested:
        validate(nested)
        raw = counter.observe("sample", nested / "core.json", CASES / "Nested.lean.in")
        modules["LoanControlNested"] = raw.decode()
    audit = counter.observe(stage, CASES / (stage + ".json"), CASES / "Audit.lean.in")
    return prior, modules, audit.decode(), (HERE / plan["main"]).read_text()


def nested_inputs(bundle, combined, nested):
    prior, extra, _, _ = inputs(bundle, combined, control=True)
    return execution_sources("nested", prior | extra, nested)


def compare(rust, lean, verify=counter.check_trace):
    profile = verify(rust)
    stats = json.loads(counter.observe("compare", rust, lean))
    check(all(stats[k] == v for k,v in profile.items()), "wrong execution profile")
    return dict(profile, lean=stats["lean"], comparisons=stats["comparisons"],
                bytes_written=stats["bytes_written"])


def controls(rust, lean, verify=counter.check_trace):
    verify(rust)
    return int(counter.observe("controls", rust, lean))


def projection(bundle, folder, first, last):
    counter.validate(folder)
    raw = machine.parents(bundle)
    selected = machine.closure(raw, ("CoreVCMixedCaller", "BorrowCertLinked", "AxiomCheck"))
    extra = machine.extension(selected, folder)[0]
    sub = dict(LoanCounterClaims=source(bundle, folder)[0],
               LoanCounterGoals=(HERE / "LoanCounterGoals.lean").read_text())
    loans = rebase.extension(folder, bundle / "ownership", rebase.read(first))[0]
    scalar = rebase.weight_proof(bundle, folder, rebase.read(last))[0]
    direct = {name: (HERE / (name + ".lean")).read_text() for name in MODULES}
    final = {name: (HERE / (name + ".lean")).read_text() for name in LAST[1:]}
    final[LAST[0]] = literal(folder)
    merged = {}
    for group in (raw, extra, sub, loans, scalar, direct, final):
        check(not merged.keys() & group.keys(), "ambiguous module name")
        merged.update(group)
    closure = machine.closure(merged, [LAST[-1]])
    parents = {key: text for key, text in closure.items() if key not in final}
    audit = counter.observe("final", CASES / "final.json", CASES / "Audit.lean.in", CASES / "Final.lean.in")
    return parents, final, audit.decode()


def negative(tree):
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    changed = json.loads(counter.observe("changed", CASES / "Changed.lean.in"))
    for _, bad in changed:
        trial = subprocess.run(["lean", "-j1", "-s131072", "-M6800", "--stdin"], cwd=tree, env=env,
                               input=bad, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check(trial.returncode == 1 and trial.stdout.count("error") == 1 and
              "Type mismatch" in trial.stdout and "published" in trial.stdout,
              "unexpected alteration result " + trial.stdout[:270])
    return [key for key, _ in changed]


def check_record(stage, expected, raw, archive):
    encode = machine.scalar.canonical
    counter.observe("counter_archive" if archive else "counter_record", encode(PLANS[stage]), encode(expected), raw)


def replay(args):
    stage = args.stage
    closing = stage == "final"
    nested = stage == "nested"
    folder = args.nested if nested else args.combined
    if closing:
        prior, modules, audit = projection(args.bundle, folder, args.rebase, args.weights)
        info = dict(prior=machine.digests(prior), final=machine.digests(modules),
                    audit=digest(audit.encode()), release=counter.ARCHIVE)
    else:
        rust = args.trace.read_bytes()
        if nested:
            prior, modules, audit, vm = nested_inputs(args.bundle, args.combined, folder)
        else:
            prior, modules, audit, vm = inputs(args.bundle, folder, control=stage == "control")
        auxiliary = machine.digests(dict(vm=vm, audit=audit))
        info = dict(prior=machine.digests(prior), modules=machine.digests(modules))
        info.update(dict(scripts=auxiliary, identity=validate(folder)) if nested else
                    dict(auxiliary=auxiliary, release=counter.ARCHIVE))
        vm_name = PLANS[stage]["main"]
        verify = trace if nested else counter.check_trace

    def observed(lean):
        return dict(inputs=info, comparison=compare(rust, lean, verify), mutations=controls(rust, lean, verify))

    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        expected = dict(inputs=info) if closing else observed((args.archive / "executions.jsonl").read_bytes())
        check_record(stage, expected, raw, True)
        if closing:
            check((args.archive / (LAST[0] + ".lean")).read_text() == modules[LAST[0]], "changed combined proof")
            print("Matched the combined proof and authenticated inputs. No Lean execution.")
        elif nested:
            print("Matched 27 receipts, typed proof inputs and 511 recorded executions. No Lean execution.")
        else:
            print("Checked the recorded proof inputs and all 511 comparisons without invoking Lean.")
        return
    with TemporaryDirectory(prefix="loan-proof-") as tmp:
        work = Path(tmp).resolve()
        trusted = len(prior) if args.trusted else 0
        if args.trusted:
            machine.load_dependencies(work, args.trusted, prior)
            print("Trusting", trusted, "source-matched parent objects.", flush=True)
        else:
            machine.replay(work, prior, args.jobs)
        logs = machine.replay(work, modules, args.jobs)
        checks = machine.execute(work, ["--stdin"], audit)
        if closing:
            expected = dict(inputs=info)
            raw = machine.scalar.canonical(dict(**expected, logs=logs, checks=checks,
                                               refused=negative(work), trusted=trusted))
        else:
            (work / vm_name).write_text(vm)
            output = machine.execute(work, ["--run", vm_name, str(folder.resolve() / "core.json")])
            lean = ("\n".join(output) + "\n").encode()
            expected = observed(lean)
            raw = machine.scalar.canonical(dict(**expected, reports=logs, axioms=checks, trusted=trusted))
    check_record(stage, expected, raw, False)
    args.out.mkdir()
    if closing:
        (args.out / (LAST[0] + ".lean")).write_text(modules[LAST[0]])
        print(*checks, digest(raw))
    else:
        (args.out / "executions.jsonl").write_bytes(lean)
        print(*checks, expected["comparison"], digest(raw))
    (args.out / "report.json").write_bytes(raw)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", choices=["goals", *PLANS], default="final")
    for key in ("bundle", "combined", "trace", "nested", "kamotsu", "observer", "rebase", "weights"):
        p.add_argument("--" + key, type=Path)
    p.add_argument("--trusted", type=Path, action="append", default=[],
                   help="reuse previously checked dependencies with identical regenerated sources")
    p.add_argument("--jobs", type=int)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--literal", type=Path)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--release", action="store_true")
    args = p.parse_args()
    if args.literal:
        print(literal(args.literal), end="")
        return
    if args.jobs is None:
        args.jobs = 2 if args.stage == "goals" else 1
    elif args.stage != "goals" and args.jobs not in (1, 2):
        p.error("--jobs must be 1 or 2")
    if args.release and args.stage != "nested":
        p.error("--release requires --stage nested")
    required = [] if args.release else ["bundle", "combined"]
    if args.stage == "final":
        required += ["rebase", "weights"]
    elif args.stage == "goals":
        required += ["out"]
    else:
        required += ["trace"]
        if args.stage == "nested":
            required += ["nested"]
    for key in required:
        if not getattr(args, key):
            p.error("--stage " + args.stage + " requires --" + key)
    if args.release:
        release(args)
    elif args.stage == "goals":
        goals(args)
    else:
        replay(args)


if __name__ == "__main__":
    main()
