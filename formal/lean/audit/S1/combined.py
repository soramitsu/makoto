"""Replay OpenLoans, OpenBoxes, BoxAgreement and the Combined package dispatcher."""
import argparse
import json
from pathlib import Path

import loan_counter as counter
import open_core as scalar_parent
import open_loans_release as release

machine = scalar_parent.machine
scalar, check, digest = machine.scalar, machine.check, scalar_parent.digest
S1, NATIVE = "Makoto.S1.", "Makoto.S1.CoreVC.Native."
STAGES = dict(loans="open_loans", boxes="open_boxes", agreement="agreement", combined="open_combined")
SPECS = {stage: json.loads((counter.CASES / (name + ".json")).read_bytes()) for stage, name in STAGES.items()}
PIN = SPECS["combined"]["pin"]
SCALAR = dict(Count=8, Guarded=8, Nested=12, Branch=4, Else=4, First=4, Join=3, Loop=6, Math=4)
SUITES = dict(scalar=SCALAR, loans=release.CASES, boxes=release.BOXES, combined=release.COMBINED)
CENSUS = json.loads((counter.CASES / "census.json").read_bytes())
CENSUS_VM = "CombinedCensusVM.lean"


def within(ns, names):
    return [ns + x for x in names.split()]


def plan(stage):
    return scalar.canonical(SPECS[stage])


def check_report(stage, inputs, raw, archive):
    counter.observe("archive" if archive else "record", plan(stage), scalar.canonical(inputs), raw)


def dependencies(bundle, parent):
    raw = (parent / "report.json").read_bytes()
    check(digest(raw) == scalar_parent.PIN, "wrong OpenCore report")
    prior, old, _, _, _, info = scalar_parent.projection(bundle)
    check(json.loads(raw)["inputs"] == info, "OpenCore inputs changed")
    prior.update(old)

    def visit(key):
        if key not in prior:
            prior[key] = (machine.HERE / (key + ".lean")).read_text()
            for name in scalar.imports(prior[key]):
                visit(name)

    visit("MutRelease")
    return prior


def folders(args):
    out = {}
    for suite, cases in SUITES.items():
        for name, count in cases.items():
            if suite == "scalar":
                base = "mixed" if name in ("Count", "Nested", "Guarded") else "structured/bundle"
                path = args.bundle / base / name
            elif suite == "combined":
                path = args.releases / name
            else:
                path = getattr(args, suite) / "releases" / name
            check(len(list((path / "arith.evidence").iterdir())) == count, f"wrong receipt count for {name}")
            out[f"{suite}/{name}"] = path
    return out


def projection(args, stage="combined"):
    prior = dependencies(args.bundle, args.parent)
    parent = scalar_parent.PIN
    prelude = (args.bundle / "mixed/Count/Prelude.lean").read_bytes()
    for current in STAGES:
        cfg = SPECS[current]
        own = current == stage
        if not own:
            archive = getattr(args, current)
            raw = (archive / "report.json").read_bytes()
            check(digest(raw) == cfg["pin"], "wrong " + cfg["root"] + " report")
        new = {key: (machine.HERE / (key + ".lean")).read_text() for key in cfg["proofs"] + cfg["linear"]}
        info = dict(parent=parent)
        code = {}
        if cfg["sample"]:
            folder = args.releases if own else archive / "releases"
            info.update(releases=release.inventory(folder, current), prelude=digest(prelude))
            generated = release.modules(current, folder / cfg["sample"], prelude)
            check(not new.keys() & generated.keys(), "overlapping generated modules")
            new.update(generated)
            code = release.sealed_scripts(current)
        if current == "loans":
            info.update(compiler=counter.COMPILER, observer=counter.OBSERVER)
        if current == "combined":
            inventory = {}
            for key, path in folders(args).items():
                files = [path / "core.json", path / "arith.ofuda", *(path / "arith.evidence").iterdir()]
                inventory[key] = {p.relative_to(path).as_posix(): digest(p.read_bytes()) for p in files}
            info["inventory"] = inventory
        check(sorted(set(new) - set(cfg["linear"])) == cfg["modules"], "changed proof coverage")
        used = machine.closure(prior | new, cfg["endpoints"])
        check(not prior.keys() & new.keys() and new.keys() <= used.keys() and
              (current != "loans" or used == prior | new), "wrong proof closure")
        before = {key: value for key, value in used.items() if key in prior}
        data = plan(current)
        audit = counter.observe(STAGES[current], data, counter.CASES / "Audit.lean.in").decode()
        scan = counter.observe("walk", data, counter.CASES / "Receipt.lean.in").decode()
        vm = (machine.HERE / (cfg["root"] + "VM.lean")).read_text()
        check(set(scalar.imports(vm)) <= new.keys(), "wrong VM imports")
        info.update(imports=machine.digests(before), proof=machine.digests(new),
                    scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)) | code)
        if own:
            return before, new, audit, scan, vm, info
        check_report(current, info, raw, True)
        prior = before | new
        parent = cfg["pin"]
    raise ValueError("unknown proof stage " + stage)


def finish(tree, logs, audit, scan, vm, args, stage):
    check(all(all("sorryAx" not in line and "error:" not in line for line in lines)
              for lines in logs.values()), "unexpected replay result")
    assumptions = machine.execute(tree, ["--stdin"], audit)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing audit")
    dependencies = machine.execute(tree, ["--stdin"], scan)
    check(len(dependencies) == len(SPECS[stage]["dependencies"]) and
          all(x.startswith("Verified ") for x in dependencies), "missing theorem dependencies")
    print(*assumptions, *dependencies, sep="\n", flush=True)
    name = SPECS[stage]["root"] + "VM.lean"
    (tree / name).write_text(vm)
    outputs = {}
    expected = json.loads(counter.observe("verdicts", plan(stage)))
    prelude = args.bundle / "mixed/Count/Prelude.lean"
    if stage == "combined":
        cases = folders(args)
    else:
        cases = {key: args.releases / key for key in SUITES["boxes" if stage == "agreement" else stage]}
    check(expected.keys() == cases.keys(), "unexpected package set")
    for key, folder in cases.items():
        names = sorted(p.name for p in (folder / "arith.evidence").iterdir())
        outputs[key] = machine.execute(tree, ["--run", name, str(folder), str(prelude), *names])
        check(outputs[key] == expected[key], f"wrong controls for {key}: {outputs[key]}")
        print(key, *outputs[key], flush=True)
    return dict(reports=logs, assumptions=assumptions, dependencies=dependencies, vm=outputs)


def census_inputs(bundle, dispatch):
    listing = {}
    for family, root in (("fixtures", bundle / "mixed/fixtures"), ("dispatch", dispatch)):
        found = {p.parent.relative_to(root).as_posix() for p in root.rglob("core.json")
                 if (p.parent / "arith.ofuda").is_file() and (p.parent / "arith.evidence").is_dir()}
        check(found == set(CENSUS[family]), "unexpected package inventory")
        listing[family] = [[name, str(root / name), sorted(f.name for f in (root / name / "arith.evidence").iterdir())]
                           for name in CENSUS[family]]
    rows = json.loads(counter.observe("census", scalar.canonical(CENSUS), scalar.canonical(listing)))
    controls = release.sealed_scripts("combined", controls=True)
    scripts = {CENSUS_VM: digest((machine.HERE / CENSUS_VM).read_bytes()),
               "combined_controls.py": controls["combined_controls"]}
    return dict(vm={key: result for key, result, _ in rows}, packages={key: files for key, _, files in rows},
                scripts=scripts, prelude=digest((bundle / "mixed/Count/Prelude.lean").read_bytes()))


def census(args):
    bundle, dispatch = args.bundle.resolve(), args.dispatch.resolve()
    data = census_inputs(bundle, dispatch)
    expected = scalar.canonical(data)
    if args.archive:
        check(not args.checked, "archive comparison takes no objects")
        counter.observe("census_archive", scalar.canonical(CENSUS), expected, args.archive / "census.json",
                        args.archive / "controls.log")
        print("Matched 3 additional scalar releases and 8 exclusions. No Lean execution.")
        return
    check(len(args.checked) == 1 and args.out, "supply one --checked tree and --out")
    tree = args.checked[0].resolve()
    report = (tree / "report.json").read_bytes()
    check(digest(report) == PIN, "wrong main report")
    captured = json.loads(report)["inputs"]
    for key, sha in (captured["imports"] | captured["proof"]).items():
        path = tree / machine.loans.proof.file(key)
        check(digest(path.read_bytes()) == sha, "changed parent " + key)
    prelude = bundle / "mixed/Count/Prelude.lean"
    for key, verdict in data["vm"].items():
        family, name = key.split("/", 1)
        root = (bundle / "mixed/fixtures" if family == "fixtures" else dispatch) / name
        names = sorted(p.name for p in (root / "arith.evidence").iterdir())
        observed = machine.execute(tree, ["--run", str(machine.HERE / CENSUS_VM), str(root), str(prelude), *names])
        check(observed == verdict, f"unexpected verdict for {key}, got {observed}")
        print(key, *observed, flush=True)
    verified = scalar.canonical(census_inputs(bundle, dispatch))
    counter.observe("census_record", scalar.canonical(CENSUS), expected, verified, b"")
    args.out.write_bytes(verified)
    print(digest(verified))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=[*STAGES, "census"], default="combined")
    for name in ("bundle", "parent", "loans", "boxes", "agreement", "dispatch"):
        parser.add_argument("--" + name, type=Path, required=name == "bundle")
    parser.add_argument("--checked", action="append", type=Path, default=[],
                        help="trust earlier objects only after matching regenerated sources")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    parser.add_argument("--releases", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    mode.add_argument("--out", type=Path)
    args = parser.parse_args()
    stage = args.stage
    if stage == "census":
        if not args.dispatch or args.work or args.releases:
            parser.error("the census requires --dispatch with --archive or --out")
        return census(args)
    if args.out or args.dispatch:
        parser.error("--out and --dispatch are census options")
    earlier = list(STAGES)[:list(STAGES).index(stage)]
    for name in ("bundle", "parent", *earlier):
        if not getattr(args, name):
            parser.error("--stage " + stage + " requires --" + name)
        setattr(args, name, getattr(args, name).resolve())
    if args.archive:
        check(not args.checked and args.releases is None, "archive comparison uses its own releases")
        args.releases = args.archive / "releases"
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == SPECS[stage]["pin"], "wrong report digest")
    elif stage == "agreement":
        check(not args.releases and not args.work.exists(), "use a fresh tree and the OpenBoxes releases")
    else:
        check(args.releases and not args.work.exists(), "supply --releases and a fresh tree")
    args.releases = ((args.boxes / "releases") if stage == "agreement" else args.releases).resolve()
    before, new, audit, scan, vm, info = projection(args, stage)
    linear = SPECS[stage]["linear"]
    summary = f"modules to rebuild including {len(linear)} linear imports." if linear else "new modules."
    print(len(before), "parents and", len(new), summary, flush=True)
    if args.archive:
        check_report(stage, info, raw, True)
        if stage == "combined":
            print("Matched proof sources, inputs and controls for 26 packages. No Lean execution.")
        else:
            print("Matched", SPECS[stage]["root"], "sources, release bytes, audit and controls. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], before)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, before, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    output = finish(tree, logs, audit, scan, vm, args, stage)
    check(projection(args, stage)[-1] == info, "source or evidence changed during replay")
    raw = scalar.canonical(dict(inputs=info, **output))
    check_report(stage, info, raw, False)
    (tree / "report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == SPECS[stage]["pin"], "report differs from qualification")


if __name__ == "__main__":
    main()
