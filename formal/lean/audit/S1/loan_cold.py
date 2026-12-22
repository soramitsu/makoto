"""Check the union of the seven mixed-loan proof closures without a parent cache."""
import argparse
import json
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory

import loan_frame as frame

order, trace, machine = frame.order, frame.trace, frame.machine
inner, vacancy, weights = trace.inner, trace.inner.vacancy, trace.inner.weights
check, digest, canonical = frame.check, frame.digest, machine.scalar.canonical
DRIVERS = dict(machine=machine, weights=weights, vacancy=vacancy, inner=inner,
               traced=trace, ordered=order, frame=frame)
EXTRA = ("LoanWeightsControls", "LoanVacancyControls", "LoanInnerChecked", "LoanInnerControls")
BASE = "ca93722aeab85460787337cc127d170c7ed13a4709d74f94ed8a20d1a388d8e4"
PIN = "bdbcaf6efe07a3ec748f6ab76a426d22c7a7655f0f80c50fd84f86b781d57c61"


def ledger(root, name):
    leaf = "loan-machine.json" if name == "machine" else "report.json"
    raw = (root / name / leaf).read_bytes()
    check(digest(raw) == DRIVERS[name].PIN, "changed incremental report " + name)
    return json.loads(raw)


def projection(bundle, root):
    ledgers = {key: ledger(root, key) for key in DRIVERS}
    combined = root / "combined"
    prior = machine.closure(machine.parents(bundle), ("CoreVCMixedCaller", "BorrowCertLinked", "AxiomCheck"))
    new, vm, audit, release = machine.extension(prior, combined)
    info = dict(prior=machine.digests(prior), extension=machine.digests(new),
                extra=machine.digests(dict(exercise=vm, audit=audit)), release=release)
    check(info == ledgers["machine"]["inputs"], "changed machine inputs")

    parents, modules, proof = frame.projection(bundle, combined, root / "nested",
                                                root / "rebase/observed.json.gz",
                                                root / "weights/observed.json.gz")
    releases = dict(count=trace.counter.ARCHIVE, nested=trace.nested.ARCHIVE)
    layout = dict(prior=machine.digests(parents), modules=machine.digests(modules),
                  audit=digest(proof.encode()), releases=releases)
    check(layout == ledgers["frame"]["inputs"], "changed frame inputs")
    core = parents | modules
    check(len(prior) == 401 and len(core) == 511 and prior.keys() - core.keys() == {"AxiomCheck"}
          and len(core.keys() - prior.keys()) == 111, "wrong shared closure")
    check(not set(EXTRA) & core.keys(), "additional module overlaps frame")
    sources = core | {"AxiomCheck": prior["AxiomCheck"]}
    sources.update({name: (machine.HERE / f"{name}.lean").read_text() for name in EXTRA})
    check(len(sources) == 516 and machine.closure(sources, (frame.MODULES[-1], "AxiomCheck", *EXTRA))
          == sources, "not a closed set of imports")

    inputs, expected = {}, {}
    for key, recorded in ledgers.items():
        fields = recorded["inputs"]
        added = fields["modules" if "modules" in fields else "extension"]
        check(not added.keys() & fields["prior"].keys(), "overlapping inputs in " + key)
        for name, tag in (fields["prior"] | added).items():
            check(inputs.setdefault(name, tag) == tag, "source disagreement at " + name)
        outputs = recorded.get("outputs", recorded)
        reports = outputs["reports" if "reports" in outputs else "replay"]
        check(reports.keys() == added.keys(), "incomplete incremental logs for " + key)
        for name, lines in reports.items():
            check(expected.setdefault(name, lines) == lines, "log disagreement at " + name)
    check(inputs == machine.digests(sources), "different sources in incremental reports")
    return sources, inputs, expected, info["prior"]


def encode(spec, inputs, reports):
    _, wanted, expected, prior = spec
    check(inputs == wanted, "different proof sources")
    check(reports.keys() == wanted.keys(), "incomplete checker ledger")
    check(all(isinstance(lines, list) and all(isinstance(line, str) and
              "sorryAx" not in line and "error:" not in line for line in lines)
              for lines in reports.values()), "invalid diagnostics")
    parent = canonical(dict(inputs=prior, reports={name: reports[name] for name in prior}))
    check(digest(parent) == BASE, "different 401-module cold replay")
    check(all(reports[k] == lines for k, lines in expected.items()), "different incremental diagnostics")
    return canonical(dict(inputs=inputs, reports=reports, parent=BASE,
                          incremental={k: v.PIN for k, v in DRIVERS.items()}))


def controls(spec, reports):
    inputs = spec[1]
    changes = [
        (inputs | {"AxiomCheck": "0" * 64}, reports),
        (inputs | {"LoanFrameLayout": "0" * 64}, reports),
        (inputs, {k: v for k, v in reports.items() if k != EXTRA[-1]}),
        (inputs, reports | {"additional": []}),
        (inputs, reports | {"BorrowCertLinked": ["altered output"]}),
        (inputs, reports | {"LoanFrameTyped": ["altered output"]}),
    ]
    for changed in changes:
        try:
            encode(spec, *changed)
        except ValueError:
            continue
        raise ValueError("accepted altered cold report")
    print("Rejected six altered ledgers before checking the outer digest.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", required=True, type=Path)
    parser.add_argument("--dispatch", required=True, type=Path)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    parser.add_argument("--controls", action="store_true")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path, help="check an existing cold report without Lean")
    mode.add_argument("--out", type=Path, help="compile from scratch and write a new report")
    args = parser.parse_args()
    check(not args.out or not args.out.exists(), "choose a fresh output directory")
    spec = projection(args.bundle.resolve(), args.dispatch.resolve())
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "unrecognized cold report")
        stored = json.loads(raw)
        reports = stored["reports"]
        check(encode(spec, stored["inputs"], reports) == raw, "different cold report")
        print("Matched all 516 sources and diagnostics. No Lean execution.")
    else:
        version = check_output(["lean", "--version"], text=True)
        check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
        with TemporaryDirectory(prefix="loan-cold-") as tmp:
            reports = machine.replay(Path(tmp).resolve(), spec[0], args.jobs)
        raw = encode(spec, spec[1], reports)
        check(digest(raw) == PIN, "fresh replay differs from the measured report")
        print("Replayed 516 modules with Lean and leanchecker.", digest(raw))
    if args.controls:
        controls(spec, reports)
    if args.out:
        args.out.mkdir()
        (args.out / "report.json").write_bytes(raw)


if __name__ == "__main__":
    main()
