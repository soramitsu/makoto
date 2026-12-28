"""Replay the grouped counter release, frame, inferred rule and recognition proofs."""
import argparse
from contextlib import redirect_stdout
from hashlib import file_digest
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_nested_sparse as flow
import loan_counter as counter

machine, nested = flow.machine, flow.nested
trace_host, digest, check = flow.trace, flow.digest, flow.check
CASES = counter.CASES
PLANS = {name:json.loads((CASES/(name+".json")).read_bytes())
         for name in ("frames", "rules", "recognize")}
RESUMED = json.loads((CASES / "resumed.json").read_bytes())
GROUPED = json.loads((CASES / "canonical.json").read_bytes())
CANONICAL = nested.STRUCTURED + "Nested.Canonical"
NS = CANONICAL + ".Recognize."
PIN = PLANS["recognize"]["pin"]
RULES_PIN = PLANS["rules"]["pin"]
OUTPUTS = PLANS["recognize"]["vm"]
FILES = ("nested/core.json", "canonical/release/core.json")


def validate(folder):
    return counter.validate(folder, archive=GROUPED["archive"], fixture=GROUPED["fixture"], total=29)


def grouped_trace(data):
    return counter.check_trace(data, trace=GROUPED["trace"])


def provenance(folder):
    return dict(tool=counter.COMPILER, observer=counter.OBSERVER, release=validate(folder / "release"),
                trace=grouped_trace((folder / "rust.json").read_bytes()),
                refused=[name for _, _, name in nested.MUTATIONS] + ["O0804"])


def produce(out, compiler, observer):
    check(not out.exists(), "choose a fresh production directory")
    out.mkdir()
    with TemporaryDirectory(prefix="canonical-loan-") as tmp:
        work = Path(tmp).resolve()
        refused = counter.produce(work, out / "release", compiler, observer,
                                  fixture=GROUPED["fixture"], mutations=nested.MUTATIONS)
        trace = counter.interpreter(work, out / "release", out / "rust.json", verify=grouped_trace)
    result = provenance(out)
    check(result["trace"] == trace and result["refused"] == refused, "changed release controls")
    (out / "release.json").write_bytes(flow.canonical(result))
    print(result)


def canonical_projection(bundle, root, archive):
    release = provenance(archive)
    check((archive / "release.json").read_bytes() == flow.canonical(release), "changed release metadata")
    parent, earlier, _, _ = flow.compose(bundle, root)
    prior = parent | earlier
    modules = GROUPED["modules"]
    check(len(prior) == 526 and not prior.keys() & set(modules), "changed parents")
    group, previous = archive / "release", root / "nested"
    generated = {
        "LoanCanonicalClaims": counter.observe(
            "grouped", group / "inventory.json", previous / "inventory.json",
            group / "definitions.txt", previous / "definitions.txt", CASES / "GroupedClaims.lean.in").decode(),
        "LoanCanonicalData": counter.observe("sample", group / "core.json", CASES / "Canonical.lean.in").decode(),
    }
    new = {k: generated[k] if k in generated else (machine.HERE / (k + ".lean")).read_text() for k in modules}
    check(machine.closure(prior | new, [modules[-1]]) == prior | new, "unreferenced proof")
    audit = counter.observe("canonical", CASES / "canonical.json", CASES / "Audit.lean.in").decode()
    scan = counter.observe("walk", CASES / "canonical.json", CASES / "GroupedWalk.lean.in").decode()
    vm = (machine.HERE / GROUPED["main"]).read_text()
    info = dict(prior=machine.digests(prior), modules=machine.digests(new), release=release,
                scripts=machine.digests(dict(audit=audit, vm=vm, dependencies=scan)))
    return prior, new, audit, scan, vm, info


def grouped_check(args):
    check(not args.archive or not args.inputs, "offline mode reads only the archive")
    root = args.dispatch.resolve()
    archive = (args.archive or args.inputs or root / "canonical").resolve()
    prior, new, audit, scan, vm, info = canonical_projection(args.bundle.resolve(), root, archive)
    print(len(prior), "parents and", len(new), "canonical proof modules.", flush=True)
    rust = (archive / "rust.json").read_bytes()

    def comparison(lean):
        return dict(inputs=info, comparison=nested.compare(rust, lean, grouped_trace),
                    mutations=nested.controls(rust, lean, grouped_trace))

    plan = flow.canonical(GROUPED)
    if args.archive:
        lean = (archive / "executions.jsonl").read_bytes()
        counter.observe("counter_archive", plan, flow.canonical(comparison(lean)), archive / "report.json")
        print("Matched 29 statements, proof projections and 511 execution comparisons. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], prior)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, prior, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    checked = machine.execute(tree, ["--stdin"], audit)
    deps = machine.execute(tree, ["--stdin"], scan)
    check(len(checked) == len(deps) == 1 and checked[0].startswith("Audited ") and
          deps[0].startswith("Verified "), "missing proof audit")
    print(*checked, *deps, flush=True)
    main = GROUPED["main"]
    (tree / main).write_text(vm)
    observed = machine.execute(tree, ["--run", main, str(archive / "release/core.json")])
    lean = ("\n".join(observed) + "\n").encode()
    fields = comparison(lean)
    raw = flow.canonical(dict(**fields, logs=logs, assumptions=checked, dependencies=deps))
    counter.observe("counter_record", plan, flow.canonical(fields), raw)
    (tree / "executions.jsonl").write_bytes(lean)
    (tree / "report.json").write_bytes(raw)
    print(fields["comparison"], digest(raw))


def walk(stage="recognize"):
    return counter.observe("walk", CASES/(stage+".json"), CASES/(stage+".lean.in")).decode()


def checked_sources(bundle, root):
    """Join the two pinned parent proofs, checking any common module twice."""
    folder = root / "canonical"
    raw = (folder / "report.json").read_bytes()
    check(digest(raw) == GROUPED["pin"], "changed grouped counter report")
    before, verified, _, _, _, previous = canonical_projection(bundle, root, folder)
    check(json.loads(raw)["inputs"] == previous, "changed counter proof inputs")
    shared = before | verified
    spec = trace_host.cold_projection(bundle, root)
    raw = (root / "cold/report.json").read_bytes()
    check(digest(raw) == trace_host.COLD["pin"], "changed cold proof report")
    saved = json.loads(raw)
    check(trace_host.cold_record(spec, saved["inputs"], saved["reports"]) == raw, "wrong cold sources")
    for name, source in spec[0].items():
        check(shared.setdefault(name, source) == source, "inconsistent module " + name)
    return shared


def inputs(root, stage, proof, read=Path.read_bytes):
    parents, new, audit, scan, vm = proof
    info = dict(imports=machine.digests(parents), proof=machine.digests(new))
    if stage == "frames":
        info.update(cold=trace_host.COLD["pin"], canonical=GROUPED["pin"], audit=digest(audit.encode()))
    else:
        info["scripts"] = machine.digests(dict(audit=audit, walk=scan, vm=vm))
        if stage == "rules":
            info["frame"] = PLANS["frames"]["pin"]
        else:
            info.update(rules=PLANS["rules"]["pin"], core={f:digest(read(root/f)) for f in FILES})
    return info


def verify(stage, info, raw, *, archive):
    counter.observe("archive" if archive else "record", CASES/(stage+".json"), flow.canonical(info), raw)


def projection(bundle, root, stage="recognize"):
    shared = checked_sources(bundle, root)
    prior = machine.closure(shared, ["LoanCanonicalControls", "LoanFrameTyped"])
    for name, plan in PLANS.items():
        modules = plan["modules"]
        new = {k:(machine.HERE/(k+".lean")).read_text() for k in modules}
        check(not shared.keys() & new.keys() and
              machine.closure(prior | new, [modules[-1]]) == prior | new, "wrong "+name+" proof closure")
        audit = counter.observe(name, CASES/(name+".json"), CASES/"Audit.lean.in").decode()
        scan = walk(name) if "dependencies" in plan else None
        vm = (machine.HERE/plan["main"]).read_text() if "main" in plan else None
        proof = prior, new, audit, scan, vm
        if name == stage:
            return proof
        raw = (root/("canonical-"+name)/"report.json").read_bytes()
        verify(name, inputs(root, name, proof), raw, archive=True)
        prior.update(new)
        shared.update(new)
    raise ValueError("unknown grouped counter proof")


def execute(tree, root, plan, info, audit, scan, vm, logs):
    assumptions = machine.execute(tree, ["--stdin"], audit)
    report = dict(inputs=info, reports=logs, assumptions=assumptions)
    if vm is not None:
        report["dependencies"] = machine.execute(tree, ["--stdin"], scan)
        (tree/plan["main"]).write_text(vm)
        paths = []
        for rel in FILES:
            path = root/rel
            if "core" in info:
                data = path.read_bytes()
                check(digest(data) == info["core"][rel], "changed Core file during replay")
                path = tree/rel
                path.parent.mkdir(exist_ok=True, parents=True)
                path.write_bytes(data)
            paths.append(str(path))
        report["vm"] = machine.execute(tree, ["--run", plan["main"], *paths])
    return report


def regular(path):
    check(path.is_file() and not path.is_symlink(), f"expected a regular file at {path}")
    return path.read_bytes()


def historical_drivers(directory):
    """Measure the producer's actual source bytes without running the old code."""
    revision = RESUMED["revision"]
    hashes = {}
    for name, expected in RESUMED["drivers"].items():
        supplied = directory / name if directory is not None else None
        hashes[name] = machine.historical_digest(f"formal/lean/audit/S1/{name}", revision, expected, supplied)
    return hashes


def inspect(tree, sources, objects, *, links=None, extras=None):
    """Inspect the live tree without following a redirected search path."""
    check(tree.is_dir() and not tree.is_symlink(), f"wrong proof tree {tree}")
    names = set()
    for path in tree.rglob("*"):
        if path.is_dir():
            check(not path.is_symlink(), f"redirected directory {path}")
        else:
            names.add(path.relative_to(tree).as_posix())
    files = {n.replace(".", "/") + ".lean": sha for n, sha in sources.items()} | (extras or {})
    check(names == set(files) | {n.replace(".", "/") + ".olean" for n in objects},
          f"wrong file inventory in {tree}")
    for rel, sha in files.items():
        check(digest(regular(tree/rel)) == sha, f"source or input mismatch {tree/rel}")
    header = bytes.fromhex(RESUMED["headers"])
    hashes = {}
    for name in sorted(objects):
        rel = name.replace(".", "/") + ".olean"
        path = tree/rel
        check(path.is_file(), "missing object " + name)
        if path.is_symlink():
            check(links and path.resolve(strict=True) == links/rel, "unexpected object link " + name)
        with path.open("rb") as stream:
            check(stream.read(len(header)) == header, "wrong Lean object format " + name)
            stream.seek(0)
            hashes[name] = file_digest(stream, "sha256").hexdigest()
    return hashes


def live_objects(work, records, info):
    parents, new = info["imports"], info["proof"]
    retained = records["resumed-parents/prior.json"]
    check(digest(retained) == RESUMED["prior"], "changed retained objects")
    prior = json.loads(retained)
    check(inspect(work/"fresh-recognizer", parents, prior) == prior, "first objects changed")
    tree = work/"resumed-parents/objects"
    objects = inspect(tree, parents, parents)
    check(all(objects.get(n) == v for n,v in prior.items()), "resumed copy changed")
    extras = {"LoanRecognizeVM.lean": info["scripts"]["vm"], "report.json": PIN, **info["core"]}
    final = inspect(work/"resumed-acceptance", parents | new, parents | new, links=tree, extras=extras)
    check(all(final[n] == v for n,v in objects.items()), "acceptance used different parents")
    return final


def replay(args):
    src = (args.work or args.archive).resolve()
    root = args.dispatch.resolve()
    records = {key: regular(src/key) for key in RESUMED["records"]}
    if args.archive:
        sealed = regular(src/"report.json")
        check(digest(sealed) == RESUMED["pin"], "unrecognized replay report")
        files = {p.relative_to(src).as_posix() for p in src.rglob("*") if p.is_symlink() or not p.is_dir()}
        check(files == set(records) | {"report.json"}, "unexpected replay archive member")

    drivers = historical_drivers(args.drivers)
    with redirect_stdout(StringIO()):
        proof = projection(args.bundle.resolve(), root)
    old, new = proof[:2]
    original = regular(root/"recognize/report.json")
    info = inputs(root, "recognize", proof, read=regular)
    check(records["resumed-acceptance/report.json"] == original and set(new) == set(json.loads(original)["reports"]),
          "changed recognizer report")
    counter.observe("archive", flow.canonical(PLANS["recognize"]), flow.canonical(info), original)
    objects = json.loads(sealed)["objects"] if args.archive else live_objects(src, records, info)

    # Send the independent project scanner's results in source order.
    # The native reader scans the exact regenerated bytes a second time.
    with TemporaryDirectory(prefix="loan-replay-") as tmp:
        files = []
        for i, (name, text) in enumerate(sorted((old | new).items())):
            path = Path(tmp)/str(i)
            path.write_bytes(text.encode())
            files.append([name, str(path), machine.scalar.imports(text)])
        metadata = dict(files=files, inputs=info, drivers=drivers, objects=objects)
        measured = counter.observe("resume", flow.canonical(RESUMED), flow.canonical(metadata), *records.values())
    raw = flow.canonical(json.loads(measured))
    if args.archive:
        check(raw == sealed, "changed source, dependency or replay record")
        print("Matched the sealed digest inventory and kernel records offline.")
    else:
        check(digest(raw) == RESUMED["pin"], "live output differs from sealed replay")
        args.out.mkdir()
        for name, data in {**records, "report.json": raw}.items():
            path = args.out/name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        print("Validated all live objects. Replay SHA-256", digest(raw))
    print("586 modules, 387 rechecked, 192 resumed, 7 acceptance modules.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    stages = p.add_mutually_exclusive_group()
    for key in ("canonical", "frames", "rules", "replay"):
        stages.add_argument("--"+key, dest="stage", action="store_const", const=key)
    p.set_defaults(stage="recognize")
    for key in ("bundle", "dispatch", "inputs", "kamotsu", "observer"):
        p.add_argument("--" + key, type=Path)
    p.add_argument("--out", type=Path, help="new directory for the consolidated replay records")
    p.add_argument("--drivers", type=Path, help="S1 source directory at the recorded producer revision")
    p.add_argument("--checked", action="append", type=Path, default=[],
                   help="trust the supplied object trees after matching regenerated sources")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    mode.add_argument("--produce", type=Path, help="build a fresh grouped release")
    args = p.parse_args()
    if args.stage != "replay" and (args.out or args.drivers):
        p.error("--out and --drivers need --replay")
    if args.stage != "canonical" and (args.inputs or args.produce or args.kamotsu or args.observer):
        p.error("--inputs, --produce, --kamotsu and --observer need --canonical")
    if args.produce:
        check(args.kamotsu and args.observer, "missing frozen compiler or observer")
        return produce(args.produce.resolve(), args.kamotsu.resolve(), args.observer.resolve())
    if not args.bundle or not args.dispatch:
        p.error("specify --bundle and --dispatch")
    if args.stage == "replay":
        if bool(args.work) != bool(args.out) or args.checked:
            p.error("--replay accepts --archive or --work with --out and no --checked")
        return replay(args)
    check(not args.archive or not args.checked, "offline comparison takes no objects")
    check(not args.work or not args.work.exists(), "use a fresh directory")
    if args.stage == "canonical":
        return grouped_check(args)
    root, stage = args.dispatch.resolve(), args.stage
    proof = projection(args.bundle.resolve(), root, stage)
    parents, new, audit, scan, vm = proof
    info = inputs(root, stage, proof)
    label, matched = {
        "frames": ("one frame corollary.", "the family and release corollaries"),
        "rules": ("three modules.", "the rule derivation and decoded controls"),
        "recognize": (f"{len(new)} new modules.", "the recognizer, proofs and both Core files"),
    }[stage]
    print(len(parents), "parents and", label, flush=True)
    if args.archive:
        verify(stage, info, (args.archive/"report.json").read_bytes(), archive=True)
        print("Matched "+matched+". No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], parents)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, parents, args.jobs)
    logs = machine.replay(tree, new, 1)
    report = execute(tree, root, PLANS[stage], info, audit, scan, vm, logs)
    raw = flow.canonical(report)
    verify(stage, info, raw, archive=False)
    (tree/"report.json").write_bytes(raw)
    print(*report["assumptions"], *report.get("dependencies", []), digest(raw),
          sep="\n" if stage=="recognize" else " ")


if __name__ == "__main__":
    main()
