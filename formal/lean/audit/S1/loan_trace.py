"""Replay the traced loan interpreter for the two typed Core releases."""
import argparse
import json
from subprocess import check_output
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_counter_final as final
import loan_counter_rebase as rebase

machine, check, digest = final.machine, final.check, final.digest
counter = final.counter
HERE = Path(__file__).resolve().parent
canonical = machine.scalar.canonical
TRACE = json.loads((counter.CASES / "trace.json").read_bytes())
COLD = json.loads((counter.CASES / "cold.json").read_bytes())
MODULES = TRACE["modules"]
VM = "LoanTraceExercise.lean"
PIN = TRACE["pin"]


def trace_audit():
    plan = counter.CASES / "trace.json"
    audit = counter.observe("traced", plan, counter.CASES / "Audit.lean.in")
    scans = counter.observe("walk", plan, counter.CASES / "Trace.lean.in")
    return (audit + scans).decode()


def projection(bundle, combined, second, prefix, suffix):
    base, closing, _ = final.projection(bundle, combined, prefix, suffix)
    initial, control_modules, _, _ = final.nested_inputs(bundle, combined, second)
    modules = {name: (HERE / f"{name}.lean").read_text() for name in MODULES}
    exercise = (HERE / VM).read_text()
    common = {}
    for group in (base, closing, initial, control_modules,
                  rebase.stack_proof("vacancy")[0], rebase.stack_proof("inner")[0]):
        for name, source in group.items():
            check(common.setdefault(name, source) == source, "ambiguous parent " + name)
    check(not common.keys() & modules.keys() and VM[:-5] not in common, "ambiguous new module")
    sources = machine.closure({**common, **modules, VM[:-5]: exercise}, [VM[:-5]])
    check(modules.keys() <= sources.keys(), "unreachable trace module")
    prior = {name: code for name, code in sources.items() if name in common}
    return prior, modules, trace_audit(), exercise


def preservation(stage, *sources):
    prior, traced, _, _ = projection(*sources)
    parents = prior | traced
    for key in ("order", "frame"):
        modules, audit = rebase.stack_proof(key)
        top = rebase.STACK[key]["modules"][-1]
        check(not parents.keys() & modules.keys(), "ambiguous " + key + " module")
        check(machine.closure(parents | modules, [top]) == parents | modules, "unreachable module")
        if key == stage:
            return parents, modules, audit
        parents.update(modules)
    raise ValueError("unknown preservation proof")


def comparisons(data, lean):
    comparison, controls = {}, {}
    for kind, (_, raw, verify) in data.items():
        comparison[kind] = final.compare(raw, lean[kind], verify)
        controls[kind] = final.controls(raw, lean[kind], verify)
    return comparison, controls


def cold_projection(bundle, root):
    """Regenerate the two overlapping closures and reconcile all seven ledgers."""
    combined = root / "combined"
    prior = machine.closure(machine.parents(bundle), ("CoreVCMixedCaller", "BorrowCertLinked", "AxiomCheck"))
    new, vm, audit, release = machine.extension(prior, combined)
    info = dict(prior=machine.digests(prior), extension=machine.digests(new),
                extra=machine.digests(dict(exercise=vm, audit=audit)), release=release)

    parents, modules, proof = preservation("frame", bundle, combined, root / "nested",
                                        root / "rebase/observed.json.gz",
                                        root / "weights/observed.json.gz")
    releases = dict(count=counter.ARCHIVE, nested=final.ARCHIVE)
    layout = dict(prior=machine.digests(parents), modules=machine.digests(modules),
                  audit=digest(proof.encode()), releases=releases)
    core = parents | modules
    check(len(prior) == 401 and len(core) == 511 and prior.keys() - core.keys() == {"AxiomCheck"}
          and len(core.keys() - prior.keys()) == 111, "wrong shared closure")
    extras = COLD["extra"]
    check(not set(extras) & core.keys(), "additional module overlaps frame")
    sources = core | {"AxiomCheck": prior["AxiomCheck"]}
    sources.update({name: (machine.HERE / f"{name}.lean").read_text() for name in extras})
    root_module = rebase.STACK["frame"]["modules"][-1]
    check(len(sources) == 516 and machine.closure(sources, (root_module, "AxiomCheck", *extras))
          == sources, "not a closed set of imports")

    ledgers = [root / name / ("loan-machine.json" if name == "machine" else "report.json")
               for name in sorted(COLD["incremental"])]
    inputs = machine.digests(sources)
    generated = canonical(dict(machine=info, frame=layout, sources=inputs))
    expected = counter.observe("cold", canonical(COLD), generated, *ledgers)
    return sources, inputs, json.loads(expected), info["prior"]


def cold_record(spec, inputs, reports):
    _, wanted, expected, prior = spec
    reference = canonical(dict(inputs=wanted, reports=expected))
    report = canonical(dict(inputs=inputs, reports=reports))
    parent = canonical(dict(inputs=prior, reports={name: reports[name] for name in prior if name in reports}))
    measured = counter.observe("cold_record", canonical(COLD), reference, report, parent)
    return canonical(json.loads(measured))


def cold_controls(spec, reports):
    inputs = spec[1]
    changes = [
        (inputs | {"AxiomCheck": "0" * 64}, reports),
        (inputs | {"LoanFrameLayout": "0" * 64}, reports),
        (inputs, {k: v for k, v in reports.items() if k != COLD["extra"][-1]}),
        (inputs, reports | {"additional": []}),
        (inputs, reports | {"BorrowCertLinked": ["altered output"]}),
        (inputs, reports | {"LoanFrameTyped": ["altered output"]}),
    ]
    for changed in changes:
        try:
            cold_record(spec, *changed)
        except ValueError:
            continue
        raise ValueError("accepted altered cold report")
    print("Rejected six altered ledgers before checking the outer digest.")


def cold_check(args):
    spec = cold_projection(args.bundle.resolve(), args.dispatch.resolve())
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == COLD["pin"], "unrecognized cold report")
        stored = json.loads(raw)
        reports = stored["reports"]
        check(cold_record(spec, stored["inputs"], reports) == raw, "different cold report")
        print("Matched all 516 sources and diagnostics. No Lean execution.")
    else:
        version = check_output(["lean", "--version"], text=True)
        check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
        with TemporaryDirectory(prefix="loan-cold-") as tmp:
            reports = machine.replay(Path(tmp).resolve(), spec[0], args.jobs)
        raw = cold_record(spec, spec[1], reports)
        check(digest(raw) == COLD["pin"], "fresh replay differs from the measured report")
        print("Replayed 516 modules with Lean and leanchecker.", digest(raw))
    if args.controls:
        cold_controls(spec, reports)
    if args.out:
        args.out.mkdir()
        (args.out / "report.json").write_bytes(raw)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", choices=("trace", "order", "frame", "cold"), default="trace")
    p.add_argument("--bundle", required=True, type=Path)
    p.add_argument("--dispatch", type=Path, help="dispatch qualification s1 directory for the cold proof")
    p.add_argument("--controls", action="store_true", help="reject six altered cold ledgers")
    for key in ("combined", "nested", "rebase", "weights"):
        p.add_argument("--" + key, type=Path)
    p.add_argument("--trace", type=Path)
    p.add_argument("--nested-trace", type=Path)
    p.add_argument("--trusted", type=Path, action="append", default=[],
                   help="trust earlier objects after matching all regenerated sources")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--archive", type=Path)
    args = p.parse_args()
    check(not args.out or not args.out.exists(), "choose a new output directory")
    check(not args.archive or not args.trusted, "offline comparison cannot use compiled objects")
    traced = args.stage == "trace"
    if traced != bool(args.trace) or traced != bool(args.nested_trace):
        p.error("--trace and --nested-trace are required only for the trace stage")
    paths = args.combined, args.nested, args.rebase, args.weights
    if args.stage == "cold":
        if not args.dispatch or args.trusted or any(paths):
            p.error("the cold proof needs --bundle and --dispatch without trusted objects or per-stage inputs")
        return cold_check(args)
    if args.dispatch or args.controls or not all(paths):
        p.error("supply --combined, --nested, --rebase and --weights, omitting --dispatch and --controls")
    sources = args.bundle, *paths
    if traced:
        prior, modules, audit, vm = projection(*sources)
        data = dict(count=(args.combined, args.trace.read_bytes(), counter.check_trace),
                    nested=(args.nested, args.nested_trace.read_bytes(), final.trace))
        extra = dict(auxiliary=machine.digests(dict(audit=audit, vm=vm)))
        label = "trace"
    else:
        prior, modules, audit = preservation(args.stage, *sources)
        extra = dict(audit=digest(audit.encode()))
        label = "schedule" if args.stage == "order" else "frame"
    info = dict(prior=machine.digests(prior), modules=machine.digests(modules),
                **extra,
                releases=dict(count=counter.ARCHIVE, nested=final.ARCHIVE))
    print(len(prior), "parent modules and", len(modules), label, "modules.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        if not traced:
            rebase.check_stage(args.stage, info, raw, archive=True)
            print("Matched both", label, "proofs and inputs. No Lean execution.")
            return
        check(digest(raw) == PIN, "unrecognized trace report")
        recorded = json.loads(raw)
        lean = {k: (args.archive / f"{k}.jsonl").read_bytes() for k in data}
        observed, mutations = comparisons(data, lean)
        check(recorded["inputs"] == info and recorded["comparison"] == observed and
              recorded["mutations"] == mutations, "changed projection, proof or differential")
        print("Matched both proofs and 1,022 recorded comparisons. No Lean execution.")
        return
    with TemporaryDirectory(prefix="loan-traced-") as tmp:
        work = Path(tmp).resolve()
        if args.trusted:
            machine.load_dependencies(work, args.trusted, prior)
            print("Trusting previously checked source-matched parent objects.", flush=True)
        else:
            machine.replay(work, prior, args.jobs)
        logs = machine.replay(work, modules, args.jobs)
        checked = machine.execute(work, ["--stdin"], audit)
        if not traced:
            raw = machine.scalar.canonical(dict(inputs=info, reports=logs, assumptions=checked))
            rebase.check_stage(args.stage, info, raw, archive=False)
            args.out.mkdir()
            (args.out / "report.json").write_bytes(raw)
            print(*checked, digest(raw))
            return
        check(len(checked) == 1 and checked[0].startswith("Audited "), "missing assumption audit")
        print(*checked, flush=True)
        (work / VM).write_text(vm)
        lean = {}
        for kind, (folder, _, _) in data.items():
            print("Running 511 traced comparisons for", kind, flush=True)
            lines = machine.execute(work, ["--run", VM, kind, str((folder / "core.json").resolve())])
            lean[kind] = ("\n".join(lines) + "\n").encode()
    observed, mutations = comparisons(data, lean)
    result = dict(inputs=info, reports=logs, assumptions=checked, comparison=observed,
                  mutations=mutations, execution_refusals_per_fixture=6)
    args.out.mkdir()
    for kind in lean:
        (args.out / f"{kind}.jsonl").write_bytes(lean[kind])
    raw = machine.scalar.canonical(result)
    (args.out / "report.json").write_bytes(raw)
    print(observed, mutations, digest(raw))


if __name__ == "__main__":
    main()
