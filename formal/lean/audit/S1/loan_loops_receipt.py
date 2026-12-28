"""Check recognized loop heads against their actual ordered receipt positions."""
import argparse
import gzip
import json
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_recognize as recognize
import loan_counter as counter
import loan_counter_rebase as rebase

machine, flow = recognize.machine, recognize.flow
check, digest = recognize.check, recognize.digest
CASES = counter.CASES
LOOPS = json.loads((CASES / "loops.json").read_bytes())
ISSUANCE = json.loads((CASES / "issuance.json").read_bytes())
PREFIX = "LoanRecognizeRelease"
obs = rebase.obs
STAGES = {
    "combined": "both loops, receipt tables and all 56 statements",
    "step": "both helper applications, statements, weight checks and controls",
    "caller": "all 20 caller applications, statements, weight checks and controls",
    "borrower": "both borrower routes and all 56 ordered claims",
    "main": "both unit entries and their empty call traces",
}


def recognition_inputs(bundle, root):
    parents, old, audit, scan, vm = recognize.projection(bundle, root)
    raw = (root / "recognize/report.json").read_bytes()
    check(digest(raw) == recognize.PIN, "wrong original recognition report")
    cores = {name: (root / name).read_bytes() for name in recognize.FILES}
    expected = dict(rules=recognize.RULES_PIN, imports=machine.digests(parents),
                    proof=machine.digests(old), core={k: digest(v) for k, v in cores.items()},
                    scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
    check(json.loads(raw)["inputs"] == expected, "changed recognition proof or Core")
    return parents | old, cores


def loop_sources(bundle, root):
    prior, cores = recognition_inputs(bundle, root)
    new, audit, scan, vm, info = receipt_stage("loops", prior, dict(recognize=recognize.PIN),
                                              root, flow.canonical(LOOPS))
    data = cores.copy()
    for i, source in enumerate(cores.values()):
        changes = json.loads(counter.observe("loop_edits", source))
        for key, text in changes.items():
            data[f"edits/{i}-{key}.json"] = text.encode()
    info["core"] = {name: digest(raw) for name, raw in data.items()}
    return prior, new, audit, scan, vm, data, info


def receipt_inputs(bundle, root, packet):
    path = root / "canonical/release"
    traces = rebase.read(packet / "observed.json.gz")
    raw = obs.canonical(traces)
    check(len(traces) == 29 and digest(raw) == ISSUANCE["observed"], "wrong native trace inventory")
    rows, doc, info = rebase.compare(path, bundle / "ownership", traces[:16], validator=recognize.validate)
    goals = obs.read(path / "inventory.json")["goals"]
    # Reuse the parent packet's encoders and proof fragments. The native
    # reader checks each shared goal, selects the cuts and binds the suffix.
    files, _ = rebase.file_proofs(rows, doc)
    basic = {
        "LoanRebaseFiles": files, "LoanRebaseSuffix": rebase.suffix_files(path, doc, goals, total=29),
        "LoanRebaseInputs": rebase.input_proofs(path, goals), **rebase.tags(doc),
        **rebase.hashes(path, ofuda_mid=ISSUANCE["ofuda"], core_mids=[*rebase.CORE_MIDS[:2], ISSUANCE["core3"]]),
    }
    proofs, _ = rebase.tail_goals(doc, goals)
    cuts = []
    for position, (blocks, state) in ISSUANCE["cuts"].items():
        name = "Goal" + position
        i = int(position)
        fragment = rebase.link.split(name, "goal", goals[i - 1]["digest"], blocks, halfway=state)
        cuts.append([i, proofs["LoanRebase" + name], fragment])
    data = dict(basic=list(basic.items()), cuts=cuts, ledger=rebase.ledger(doc), goals=len(goals),
                obligations=len(doc["obligations"]))
    sources = json.loads(counter.observe(
        "issue", flow.canonical(ISSUANCE), obs.canonical(data), path / "inventory.json",
        root / "nested/inventory.json", CASES / "SharedGoal.lean.in"))
    runs, info["scalar"] = json.loads(counter.observe(
        "issued29", path / "arith.ofuda", path / "inventory.json", path / "definitions.txt",
        raw, path / "arith.evidence", CASES / "ReleaseRun.lean.in"))
    for i, (run, active) in enumerate(zip(runs, flow.active(raw, 29), strict=True), 17):
        sources[PREFIX + f"Run{i}"] = run
        sources[PREFIX + f"Proof{i}"] = active
    info["all_traces"] = digest(raw)
    return sources, info


def signed_projection(bundle, root, packet):
    prior, cores = recognition_inputs(bundle, root)
    generated, production = receipt_inputs(bundle, root, packet)
    new = {PREFIX + s: (machine.HERE / (PREFIX + s + ".lean")).read_text()
           for s in ("Index", "Rows", "", "Earlier", "Latest", "Controls", "Payload")}
    check(not new.keys() & generated.keys(), "generated module conflict")
    new.update(generated)
    check(sorted(new) == ISSUANCE["modules"] and not prior.keys() & new.keys() and
          machine.closure(prior | new, [ISSUANCE["root"]]) == prior | new, "detached or shadowed module")
    plan = flow.canonical(ISSUANCE)
    audit = counter.observe("issuance", plan, CASES / "Audit.lean.in").decode()
    scan = counter.observe("walk", plan, CASES / "IssuanceWalk.lean.in").decode()
    vm = (machine.HERE / ISSUANCE["main"]).read_text()
    labels = [obs.tagged("ofuda", (root / name / "arith.ofuda").read_bytes()) for name in ("nested", "canonical/release")]
    scripts = machine.digests(dict(audit=audit, walk=scan, vm=vm))
    inputs = dict(parent=recognize.PIN, imports=machine.digests(prior), proof=machine.digests(new),
                  scripts=scripts, production=production, core={k: digest(v) for k, v in cores.items()},
                  labels=labels, prelude=obs.sha(obs.identity.PRELUDE))
    return prior, new, audit, scan, vm, inputs


def signed_check(args):
    root = args.dispatch.resolve()
    packet = (args.work or args.archive).resolve()
    if args.work:
        if args.harness:
            path, harness = root / "canonical/release", args.harness.resolve()
            rows = rebase.observe(path, harness) + rebase.observe(path, harness, suffix=True)
            packet.mkdir()
            with (packet / "observed.json.gz").open("xb") as out:
                out.write(gzip.compress(obs.canonical(rows), mtime=0))
        else:
            packet.mkdir()
            shutil.copyfile(args.observed, packet / "observed.json.gz")
    prior, new, audit, sweep, vm, inputs = signed_projection(args.bundle.resolve(), root, packet)
    print(f"Matched {len(prior)} prior and {len(new)} new modules, 56 ordered receipts.", flush=True)
    main = ISSUANCE["main"]
    if args.emit:
        args.emit.mkdir()
        for name, code in (prior | new).items():
            dest = args.emit / machine.loans.proof.file(name)
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_text(code)
        (args.emit / (PREFIX + "Audit.lean")).write_text(audit)
        (args.emit / (PREFIX + "Walk.lean")).write_text(sweep)
        (args.emit / main).write_text(vm)
    plan = flow.canonical(ISSUANCE)
    if args.archive:
        raw = (packet / "report.json").read_bytes()
        validate(plan, inputs, raw, archive=True)
        saved = json.loads(raw)
        check(flow.canonical({name: saved[name] for name in ("inputs", "reports", "assumptions", "dependencies", "vm")})
              == raw, "different source, observation or replay")
        print("Matched both releases, production traces and sealed checks without Lean.")
        return
    version = subprocess.check_output(["lean", "--version"], text=True)
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    with TemporaryDirectory(prefix="counter-release-") as tmp:
        tree = Path(tmp).resolve()
        if args.checked:
            machine.load_dependencies(tree, [d.resolve() for d in args.checked], prior)
            print("Trusting earlier objects after matching their sources.", flush=True)
        else:
            machine.replay(tree, prior, args.jobs)
        reports = machine.replay(tree, new, args.jobs)
        assumptions = machine.execute(tree, ["--stdin"], audit)
        dependencies = machine.execute(tree, ["--stdin"], sweep)
        (tree / main).write_text(vm)
        files = [str(obs.identity.PRELUDE), str(root / "nested"), str(root / "canonical/release")]
        outputs = machine.execute(tree, ["--run", main, *files, *inputs["labels"]])
    raw = flow.canonical(dict(inputs=inputs, reports=reports, assumptions=assumptions,
                              dependencies=dependencies, vm=outputs))
    validate(plan, inputs, raw, archive=False)
    (packet / "report.json").write_bytes(raw)
    print(*assumptions, *dependencies, *outputs, digest(raw), sep="\n")


def projection(bundle, root, annotations, release):
    before, prior_loops, _, _, _, _, expected = loop_sources(bundle, root)
    raw = (annotations / "report.json").read_bytes()
    check(digest(raw) == LOOPS["pin"] and json.loads(raw)["inputs"] == expected,
          "wrong annotation report or proof sources")
    common, signed, _, _, _, inputs = signed_projection(bundle, root, release)
    raw = (release / "report.json").read_bytes()
    check(digest(raw) == ISSUANCE["pin"] and json.loads(raw)["inputs"] == inputs,
          "wrong receipt report or proof sources")
    check(before == common and not prior_loops.keys() & signed.keys(), "wrong shared closure")
    return before | prior_loops | signed


def receipt_stage(stage, prior, bindings, dispatch, spec):
    """Regenerate the named sources before compiling or checking any saved report."""
    plan = json.loads(spec)
    audit = counter.observe(stage, spec, CASES / "Audit.lean.in").decode()
    scan = counter.observe("walk", spec, CASES / "Receipt.lean.in").decode()
    new = {}
    if stage == "combined":
        for folder, count in (("nested", "27"), ("canonical/release", "29")):
            inventory = dispatch / folder / "inventory.json"
            source = counter.observe("published" + count, inventory, CASES / "Published.lean.in")
            new["LoanLoopsReceiptClaims" + count] = source.decode()
    elif stage == "caller":
        new = json.loads(counter.observe("rows", CASES / "rows.json", CASES / "Caller.lean.in",
                                         CASES / "Rows.lean.in", CASES / "Invoice.lean.in"))
        check(len(new) == 29 and new.keys() <= set(plan["modules"]), "wrong generated caller proof set")
    for name in plan["modules"]:
        if name not in new:
            new[name] = (machine.HERE / (name + ".lean")).read_text()
    check(not prior.keys() & new.keys() and machine.closure(prior | new, [plan["root"]]) == prior | new,
          "detached or colliding " + stage + " module")
    vm = (machine.HERE / plan["main"]).read_text()
    info = dict(bindings, imports=machine.digests(prior), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
    return new, audit, scan, vm, info


def validate(spec, info, raw, *, archive):
    counter.observe("archive" if archive else "record", spec, flow.canonical(info), raw)


def main():
    stages = tuple(STAGES)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", choices=("loops", "issuance", *stages), default="combined")
    for key in ("bundle", "dispatch", "loops", "release"):
        p.add_argument("--" + key, type=Path, required=key in ("bundle", "dispatch"))
    for key in stages[:-1]:
        p.add_argument("--" + key, type=Path)
    p.add_argument("--checked", action="append", type=Path, default=[],
                   help="trust supplied objects after matching regenerated parent sources")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    traces = p.add_mutually_exclusive_group()
    traces.add_argument("--harness", type=Path)
    traces.add_argument("--observed", type=Path)
    p.add_argument("--emit", type=Path, help="optional fresh directory for reconstructed proof sources")
    args = p.parse_args()
    check(not args.archive or not args.checked, "offline comparison takes no objects")
    check(not args.work or not args.work.exists(), "use a fresh directory")
    if args.stage == "issuance":
        if args.archive and (args.harness or args.observed):
            p.error("offline comparison does not take tools or alternative traces")
        if args.work and not (args.harness or args.observed):
            p.error("use --harness or --observed with --work")
        if any(getattr(args, key) for key in ("loops", "release", *stages[:-1])):
            p.error("--stage issuance takes only the original recognition inputs")
        return signed_check(args)
    if args.harness or args.observed or args.emit:
        p.error("--harness, --observed and --emit require --stage issuance")
    dispatch = args.dispatch.resolve()
    data = {}
    if args.stage == "loops":
        if any(getattr(args, key) for key in ("loops", "release", *stages[:-1])):
            p.error("--stage loops takes only the original recognition inputs")
        prior, new, audit, scan, vm, data, info = loop_sources(args.bundle.resolve(), dispatch)
        spec = flow.canonical(LOOPS)
        message = "loop proofs, both Core files and 30 edits"
    else:
        if not args.loops or not args.release:
            p.error("supply --loops and --release for a receipt check")
        parents = stages[:stages.index(args.stage)]
        for key in stages[:-1]:
            if (key in parents) != (getattr(args, key) is not None):
                p.error(("required " if key in parents else "unexpected ") + "--" + key + " for " + args.stage)
        spec = (CASES / (args.stage + ".json")).read_bytes()
        if args.archive and args.stage in ("caller", "borrower", "main"):
            check(digest((args.archive / "report.json").read_bytes()) == json.loads(spec)["pin"],
                  "wrong " + args.stage + " report")
        prior = projection(args.bundle.resolve(), dispatch, args.loops.resolve(), args.release.resolve())
        bindings = dict(loops=LOOPS["pin"], release=ISSUANCE["pin"])
        for parent in parents:
            plan = (CASES / (parent + ".json")).read_bytes()
            new, _, _, _, info = receipt_stage(parent, prior, bindings, dispatch, plan)
            raw = (getattr(args, parent) / "report.json").read_bytes()
            validate(plan, info, raw, archive=True)
            bindings = {parent: digest(raw)}
            prior.update(new)
        new, audit, scan, vm, info = receipt_stage(args.stage, prior, bindings, dispatch, spec)
        message = STAGES[args.stage]
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        validate(spec, info, (args.archive / "report.json").read_bytes(), archive=True)
        print("Matched " + message + ". No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], prior)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, prior, args.jobs)
    jobs = 1 if args.stage in ("loops", "combined", "step") else args.jobs
    logs = machine.replay(tree, new, jobs)
    assumptions = machine.execute(tree, ["--stdin"], audit)
    if data:
        check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing audit")
    deps = machine.execute(tree, ["--stdin"], scan)
    if data:
        check(len(deps) == 2 and all(x.startswith("Verified ") for x in deps), "missing scan")
    name = json.loads(spec)["main"]
    (tree / name).write_text(vm)
    for rel, body in data.items():
        target = tree / rel
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(body)
    outputs = machine.execute(tree, ["--run", name, *data])
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                              dependencies=deps, vm=outputs))
    validate(spec, info, raw, archive=False)
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *deps, *([] if data else outputs), digest(raw), sep="\n")


if __name__ == "__main__":
    main()
