"""Replay the 27 nested receipts, their uses along each path and the active scalar rows."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import loan_trace as trace
import loan_lengths as lengths
import loan_counter_rebase as rebase
import loan_counter_final as nested

machine, check = nested.machine, nested.check
counter, obs = nested.counter, rebase.obs
canonical, digest = trace.canonical, trace.digest
PLANS = {stage: json.loads((counter.CASES / (stage + ".json")).read_bytes()) for stage in ("receipts", "binding", "flow", "sparse")}


def claim_inputs(bundle, folder, observed):
    traces = rebase.read(observed)
    rows, doc, report = rebase.compare(folder, bundle / "ownership", traces[:16], validator=nested.validate)
    goals = obs.read(folder / "inventory.json")["goals"]
    lower, _ = rebase.file_proofs(rows, doc)
    upper = rebase.suffix_files(folder, doc, goals, total=27)
    replay, report["scalar"] = json.loads(counter.observe(
        "issued", folder / "arith.ofuda", folder / "inventory.json", folder / "definitions.txt",
        obs.canonical(traces), folder / "arith.evidence", counter.CASES / "ReceiptReplay.lean.in",
        counter.CASES / "ReceiptRow.lean.in"))
    report["observed"] = digest(observed.read_bytes())
    nested.validate(folder)
    sources = {
        "LoanNestedFiles": counter.observe("specialize", lower.encode()).decode(),
        "LoanNestedSuffix": counter.observe("specialize", upper.encode()).decode(),
        "LoanNestedClaims": counter.observe("literal_suffix", folder / "inventory.json",
                                             counter.CASES / "ReceiptClaims.lean.in").decode(),
        "LoanNestedReplay": replay,
    }
    check(list(sources) == PLANS["receipts"]["modules"], "changed receipt coverage")
    extra = {name: (machine.HERE / (name + ".lean")).read_text() for name in
             ("LoanRebase", "LoanWeights", "LoanWeightsSound", "LoanCounterGoals")}
    closure = machine.closure(machine.parents(bundle) | extra | sources, sources.keys())
    parents = {k: v for k, v in closure.items() if k not in sources}
    script = audit("receipts")
    info = dict(production=report, prior=machine.digests(parents), modules=machine.digests(sources),
                audit=digest(script.encode()))
    return parents, sources, script, info


def receipt_check(args):
    if args.harness:
        check(args.work, "use a fresh output directory with the observer")
        folder, tool = args.nested.resolve(), args.harness.resolve()
        traces = rebase.observe(folder, tool) + rebase.observe(folder, tool, suffix=True)
        with args.observed.open("xb") as out:
            out.write(gzip.compress(obs.canonical(traces), mtime=0))
    prior, sources, script, info = claim_inputs(args.bundle, args.nested, args.observed)
    plan = canonical(PLANS["receipts"])
    if args.archive:
        counter.observe("archive", plan, canonical(info), args.archive / "report.json")
        print("Matched 27 typed receipts, host calls and original claims. No Lean execution.")
        return
    with TemporaryDirectory(prefix="loan-claims-") as tmp:
        tree = Path(tmp).resolve()
        if args.checked:
            machine.load_dependencies(tree, args.checked, prior)
            print("Trusting", len(prior), "source-matched parent objects.", flush=True)
        else:
            machine.replay(tree, prior, args.jobs)
        logs = machine.replay(tree, sources, args.jobs)
        checks = machine.execute(tree, ["--stdin"], script)
        check(len(checks) == 1 and checks[0].startswith("Audited "), "missing assumption audit")
    raw = canonical(dict(inputs=info, logs=logs, assumptions=checks, trusted=len(prior) if args.checked else 0))
    counter.observe("record", plan, canonical(info), raw)
    args.work.mkdir()
    (args.work / "report.json").write_bytes(raw)
    print(*checks, digest(raw))


def binding_modules(folder):
    doc = obs.read(folder / "arith.ofuda")
    goals = obs.read(folder / "inventory.json")["goals"]
    plan = PLANS["binding"]
    check(len(goals) == len(doc["obligations"]) == 27, "wrong manifest length")
    cuts = [*rebase.CORE_MIDS[:2], plan["last"]]
    proofs, _ = rebase.tail_goals(doc, goals)
    fragments = {
        **rebase.hashes(folder, ofuda_mid=plan["ofuda"], core_mids=cuts), **rebase.tags(doc), **proofs,
        "LoanRebaseLedger": rebase.ledger(doc), "LoanRebaseInputs": rebase.input_proofs(folder, goals),
        "LoanRebaseBound": (machine.HERE / "LoanRebaseBound.lean").read_text(),
    }
    split = [rebase.link.split(f"Goal{i}", "goal", goals[i - 1]["digest"], 68, halfway=plan["mid"])
             for i in (18, 19)]
    data = dict(modules=list(fragments.items()), split=split, goals=len(goals), obligations=len(doc["obligations"]))
    return json.loads(counter.observe("bind", canonical(plan), canonical(data), machine.HERE / "LoanRebase.lean"))


def audit(stage):
    return counter.observe(stage, canonical(PLANS[stage]), counter.CASES / "Audit.lean.in").decode()


def include(base, group):
    for name, text in group.items():
        check(base.setdefault(name, text) == text, "different parent source " + name)


def binding_inputs(bundle, combined, folder, observed):
    prior, core, _, _ = nested.nested_inputs(bundle, combined, folder)
    support, new, _, _ = claim_inputs(bundle, folder, observed)
    base = machine.parents(bundle)
    base["LoanRebaseChain"] = (machine.HERE / "LoanRebaseChain.lean").read_text()
    for group in (prior, core, support):
        include(base, group)
    sources = new | binding_modules(folder)
    sources["LoanNestedFinal"] = (machine.HERE / "LoanNestedFinal.lean").read_text()
    check(list(sources) == PLANS["binding"]["modules"], "changed binding coverage")
    check(not sources.keys() & base.keys(), "duplicate proof name")
    closure = machine.closure(base | sources, ["LoanNestedFinal"])
    check(sources.keys() <= closure.keys(), "missing receipt proof")
    deps = {k: v for k, v in closure.items() if k not in sources}
    return deps, sources, audit("binding")


def proof_inputs(bundle, root):
    parents, _, _, _ = trace.cold_projection(bundle, root)
    sources = parents.copy()
    before, extra, _, _ = lengths.projection(bundle / "ownership", root, root / "lengths")
    include(sources, before)
    include(sources, extra)
    include(sources, {"LoanControlReject": (machine.HERE / "LoanControlReject.lean").read_text()})
    prior, new, _ = binding_inputs(bundle, root / "combined", root / "nested", root / "nested-observed.json.gz")
    include(sources, prior)
    include(sources, new)
    proofs = PLANS["flow"]["modules"]
    check(not set(proofs).intersection(sources), "duplicate proof")
    include(sources, {name: (machine.HERE / (name + ".lean")).read_text() for name in proofs})
    closure = machine.closure(sources, [proofs[-1]])
    check(set(proofs) <= set(closure), "incomplete flow proof")
    return ({k: v for k, v in closure.items() if k in parents},
            {k: v for k, v in closure.items() if k not in parents}, audit("flow"))


def negative(tree):
    changed = counter.observe("altered", canonical(PLANS["binding"]), machine.HERE / "LoanNestedFinal.lean")
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    for pos, code in json.loads(changed):
        trial = subprocess.run(["lean", "-j1", "-s131072", "-M6800", "--stdin"], input=code, text=True,
                               cwd=tree, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check(trial.returncode == 1 and trial.stdout.count("error") == 1 and
              "Type mismatch" in trial.stdout and "all_statements" in trial.stdout,
              "wrong alteration verdict " + trial.stdout[:400])
        print("Refused false claim", pos, flush=True)


def active(traces, total):
    return json.loads(counter.observe("support" + str(total), counter.CASES / "support.json", traces,
                                      counter.CASES / "Active.lean.in", counter.CASES / "Justify.lean.in"))


def compose(bundle, root):
    old, more, _ = proof_inputs(bundle, root)
    parents = old | more
    traces = obs.canonical(rebase.read(root / "nested-observed.json.gz"))
    plan = PLANS["sparse"]
    inputs = {f"LoanActive{i}": text for i, text in enumerate(active(traces, 27), 17)}
    for name in ("LoanNestedSparse", "LoanNestedEvidence", "LoanNestedContracts", "LoanNestedPost", "LoanNestedPackage"):
        inputs[name] = (machine.HERE / (name + ".lean")).read_text()
    check(sorted(inputs) == plan["modules"] and not inputs.keys() & parents.keys(), "changed or shadowed source")
    linked = machine.closure(parents | inputs, [plan["root"]])
    check(linked == parents | inputs, "unaccounted input")
    scans = counter.observe("walk", canonical(plan), counter.CASES / "SparseWalk.lean.in")
    return parents, inputs, audit("sparse"), json.loads(scans)


def replay(args):
    stage = args.stage
    plan = PLANS[stage]
    scans = []
    if stage == "sparse":
        prior, sources, script, scans = compose(args.bundle.resolve(), args.dispatch.resolve())
        print("Parent modules", len(prior), "additional", len(sources), flush=True)
        info = dict(prior=machine.digests(prior), extension=machine.digests(sources),
                    audit=digest(script.encode()), sweep=[digest(scan.encode()) for scan in scans],
                    release=nested.ARCHIVE)
        message = "Matched all 16 calls, sparse matrices and proof inputs. No Lean execution."
    elif stage == "binding":
        prior, sources, script = binding_inputs(args.bundle, args.combined, args.nested, args.observed)
        info = dict(deps=machine.digests(prior), new=machine.digests(sources),
                    audit=digest(script.encode()), release=nested.ARCHIVE)
        message = "Matched 27 goal, evidence, manifest and execution proof inputs. No Lean execution."
    else:
        prior, sources, script = proof_inputs(args.bundle.resolve(), args.dispatch.resolve())
        print("Dependencies from cold set", len(prior), "additional modules", len(sources), flush=True)
        info = dict(prior=machine.digests(prior), extra=machine.digests(sources), audit=digest(script.encode()),
                    binding=PLANS["binding"]["pin"], negative=PLANS["binding"]["altered"], release=nested.ARCHIVE)
        message = "Matched all claim applications and negative controls. No Lean execution."
    if args.archive:
        if stage != "binding":
            check(not args.checked, "offline check needs no object tree")
        counter.observe("archive", canonical(plan), canonical(info), args.archive / "report.json")
        print(message)
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, args.checked, prior)
        if stage == "binding":
            print("Trusting", len(prior), "source-matched parent objects.", flush=True)
    else:
        machine.replay(tree, prior, args.jobs)
    logs = machine.replay(tree, sources, args.jobs)
    assumptions = machine.execute(tree, ["--stdin"], script)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing assumption audit")
    dependencies = []
    if stage == "sparse":
        dependencies = [line for scan in scans for line in machine.execute(tree, ["--stdin"], scan)]
        report = dict(inputs=info, reports=logs, axioms=assumptions, closure=dependencies)
    else:
        negative(tree)
        report = dict(inputs=info, logs=logs, assumptions=assumptions)
    if stage == "binding":
        report.update(refused=plan["altered"], trusted=len(prior) if args.checked else 0)
    raw = canonical(report)
    counter.observe("record", canonical(plan), canonical(info), raw)
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *dependencies, digest(raw))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stage", choices=("claims", "binding", "flow", "sparse"), default="sparse")
    p.add_argument("--bundle", type=Path, required=True)
    for name in ("combined", "nested", "observed", "dispatch", "harness"):
        p.add_argument("--" + name, type=Path)
    p.add_argument("--checked", "--trusted", type=Path, action="append", default=[],
                   help="reuse objects only after comparing their source closure")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--work", "--out", type=Path)
    group.add_argument("--archive", type=Path)
    opts = p.parse_args()
    required = {"claims": ("nested", "observed"), "binding": ("combined", "nested", "observed")}
    for arg in required.get(opts.stage, ("dispatch",)):
        if not getattr(opts, arg):
            p.error("--stage " + opts.stage + " requires --" + arg)
    if opts.stage == "claims":
        return receipt_check(opts)
    if opts.harness:
        p.error("--harness requires --stage claims")
    replay(opts)


if __name__ == "__main__":
    main()
