"""Raw Core control proof, component visibility and Rust interpreter comparison."""
import argparse
from collections import Counter
import json
from pathlib import Path

import loan_machine as machine
import raw_observe as rust

digest,check,HERE,ROOT = rust.digest,rust.check,rust.HERE,rust.ROOT
MODULES = ["Raw" + name for name in "Control Step Simulation Progress Run Ownership Visibility Package".split()]
TARGETS = ["Makoto.S1.Raw." + name for name in """
target missing fetchWindow switchOnce initial exits actions simulation unrollCost actionCost decreases
projects splice completes nonvacuous safe universal unique sound Ownership.taken Ownership.destroyed
Ownership.reverseOrder Ownership.read Ownership.dropped Ownership.repaired Ownership.stale Ownership.window Ownership.transfer Ownership.preserves Ownership.observed Ownership.invisible
""".split()]
AUDIT = machine.scalar.verified.theorem_audit(MODULES,TARGETS,["RawPackage","RawVisibility"])
VM = "RawVM.lean"
PIN = "d04ecfbc5c553567e668c7d0972ba74679eb295b812ebab9bc8a955890b36e80"


def sources():
    files = {"CoreJson": HERE.parent / "NativeProof/CoreJson.lean",
             "CoreBytes": ROOT / "formal/native/windows/CoreBytes.lean"}
    for key in ["SchemaSyntax","Schema",*MODULES]:
        files[key] = HERE / (key + ".lean")
    return {name:p.read_text() for name,p in files.items()}


def production():
    paths = [ROOT / f for f in ["Cargo.toml","Cargo.lock","std/intrinsics.spec.mkt"]]
    paths.extend((ROOT/"crates").glob("*/Cargo.toml"))
    for crate in ("base","core","syntax","front","validate","interp"):
        folder = ROOT/"crates"/("makoto-"+crate)
        paths.extend((folder/"src").rglob("*.rs"))
        if (folder/"build.rs").exists():
            paths.append(folder/"build.rs")
    return {str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sorted(paths)}


def inputs(interpreter=None):
    exec_source = (interpreter or ROOT/rust.EXEC).read_bytes()
    scripts = {f:(HERE/f).read_text() for f in ["raw_observe.rs","raw_observe.py",VM]}
    scripts.update(audit=AUDIT, observer=rust.instrument(exec_source.decode()))
    origin = production()
    origin[rust.EXEC] = digest(exec_source)
    return dict(lean=machine.digests(sources()),scripts=machine.digests(scripts),rust=origin)


def statements(table, fid, code):
    for stmt in code or []:
        kind = stmt["kind"]
        tag, args = next(iter(kind.items())) if isinstance(kind,dict) else (kind,None)
        key = fid,stmt["site"]
        check(key not in table,"duplicate site")
        table[key] = tag
        if tag == "While":
            statements(table,fid,args["head"])
            statements(table,fid,args["body"])
        if tag == "If":
            statements(table,fid,args["then_block"])
            statements(table,fid,args["else_block"])
        if tag == "Switch":
            for arm in args["arms"]:
                statements(table,fid,arm["body"])


def coverage(files):
    positions, outcomes, instructions, phases, marks = 0, Counter(), Counter(), Counter(), Counter()
    results = {}
    for key in sorted(files):
        if not key.endswith(".runs"):
            continue
        name = key.removesuffix(".runs")
        table = {}
        for fid,fn in enumerate(json.loads(files[name+".json"])["fns"]):
            statements(table,fid,fn["body"])
        tally = 0
        for limit,depth,outcome,ticks,rows in json.loads(files[key]):
            outcomes[["return","unreachable","stepLimit","callLimit"][outcome]] += 1
            tally += len(rows)
            for tid,fid,d,mode,pc,site,mark,choice in rows:
                marks[str(mark)] += 1
                phases[str(mode)] += 1
                if mode == 0 and mark not in (8,9) and (mark != 11 or outcome == 1):
                    instructions[table[fid,site]] += 1
        positions += tally
        results[name] = f"{name} 4 runs {tally} positions 16 refused edits"
    check(len(instructions) == 17 and sum(outcomes.values()) == 48 and len(outcomes) == 4,
          "missing cases")
    return dict(ordered=[results[k] for k in sorted(results)],positions=positions,outcomes=outcomes,
                instructions=instructions,phases=phases,marks=marks,
                files={k:digest(v) for k,v in files.items()})


def validate(data,info,stats):
    check(data["inputs"] == info and data["coverage"] == stats, "different sources or observations")
    check(set(data["proof"]) == set(info["lean"]), "missing leanchecker output")
    check(data["controls"] == stats["ordered"], "VM comparison failed")
    check(len(data["audit"]) == 1 and data["audit"][0].startswith("Audited "), "assumption audit")
    print("Matched 12 programs, 48 runs,",stats["positions"],"positions, 17 statement kinds and 192 controls.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--work",type=Path)
    mode.add_argument("--archive",type=Path)
    ap.add_argument("--jobs",type=int,choices=(1,2),default=1)
    ap.add_argument("--interpreter", type=Path, help="exact pre-repair source required by this report")
    args = ap.parse_args()
    interpreter = args.interpreter or (args.archive / "exec.rs" if args.archive else None)
    info = inputs(interpreter)
    if interpreter:
        print("Using the pinned pre-repair interpreter source.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "wrong raw control report")
        captures = args.archive / "observed"
        files = rust.artifacts((captures / "rust.txt").read_text(),captures)
        check(files == {p.name:p.read_bytes() for p in captures.iterdir()},"different captured files")
        validate(json.loads(raw),info,coverage(files))
        print("No Rust or Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    lean = tree / "lean"
    lean.mkdir()
    proof = machine.replay(lean,sources(),args.jobs)
    audit = machine.execute(lean,["--stdin"],AUDIT)
    print(*audit,flush=True)
    scratch = tree / "source"
    rust.prepare(scratch)
    if interpreter:
        (scratch / rust.EXEC).write_text(rust.instrument(interpreter.read_text()))
    observed = tree / "observed"
    log = rust.observe(scratch,observed)
    files = rust.artifacts(log,observed)
    for key,raw in files.items():
        (observed/key).write_bytes(raw)
    stats = coverage(files)
    (lean / VM).write_bytes((HERE / VM).read_bytes())
    controls = machine.execute(lean,["--run",VM,str(observed)])
    print(*controls,sep="\n",flush=True)
    data = dict(inputs=info,proof=proof,audit=audit,controls=controls,coverage=stats)
    validate(data,info,stats)
    check(inputs(interpreter) == info,"sources changed during replay")
    raw = machine.scalar.canonical(data)
    (tree/"report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == PIN,"different raw control report")


if __name__ == "__main__":
    main()
